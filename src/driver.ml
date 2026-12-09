(** CLI boundary for the certified two-system lineage merge delivery.

    Trust boundary
    --------------
    The verification and decision engines are the extracted Coq development
    ([Lineage_core.produce], [Lineage_core.verify_cert],
    [Lineage_core.report_*]); their Coq sources carry the soundness proofs
    ([verify_cert_sound], [check_acyclic_cert_sound],
    [check_cycle_has_cycle]) and [Print Assumptions] reports no axioms.

    This file is the compact byte-level I/O boundary.  It parses the
    [.lyn] graph and [.lyncert] certificate bytes directly into the same
    [Lineage_core.edge] / [Lineage_core.cert] records the Coq parser would
    build (the grammar and the physical-line / error-message conventions are
    mirrored from [coq/Parse.v]), and streams the producer's certificate to
    disk in the canonical grammar emitted by [coq/Emit.v].  Going through
    Coq [string] (which extracts to [char list], one cons cell per byte)
    made the 100k-edge TOPO certificate peak past the 128 MiB gate; the
    native boundary keeps the same verified checker while using one compact
    [string] per input file and integer/record structures.

    The small embedded [selftest], [refdecide] and [help] paths still use
    the Coq char-text entries unchanged, so the pure Coq parse -> produce ->
    emit -> parse -> verify round trip is exercised on every run.
*)

(* ---------------------------------------------------------------------- *)
(* Small char-list <-> string helpers for the remaining Coq text entries.  *)
(* ---------------------------------------------------------------------- *)

let chars_of_string s =
  let rec go i acc =
    if i < 0 then acc else go (i - 1) (String.get s i :: acc)
  in
  go (String.length s - 1) []

let string_of_chars cs =
  let b = Buffer.create (List.length cs) in
  List.iter (Buffer.add_char b) cs;
  Buffer.contents b

let read_file path =
  let ic = open_in_bin path in
  try
    let len = in_channel_length ic in
    let s = really_input_string ic len in
    close_in ic;
    s
  with exn ->
    close_in ic;
    raise exn

let print_report out =
  print_string (string_of_chars out);
  flush stdout

(** Default certificate path: strip a trailing [.lyn] and append
    [.<kind>.lyncert], otherwise append [.<kind>.lyncert]. *)
let default_cert_path input kind =
  let suffix = "." ^ kind ^ ".lyncert" in
  if Filename.check_suffix input ".lyn" then
    Filename.chop_suffix input ".lyn" ^ suffix
  else
    input ^ suffix

let usage () =
  Printf.eprintf
    ("lineage: certified two-system lineage merge decision\n" ^^
     "usage:\n" ^^
     "  lineage decide <graph.lyn> [--cert-out <file>]\n" ^^
     "  lineage verify <graph.lyn> <cert.lyncert>\n" ^^
     "  lineage refdecide <graph.lyn>\n" ^^
     "  lineage selftest\n" ^^
     "  lineage help\n")

(* ---------------------------------------------------------------------- *)
(* Native byte scanner: whitespace exactly as Parse.v [is_ws]             *)
(* (space 32, tab 9, CR 13); lines split on LF (10), including the        *)
(* final empty segment produced by [collect_lines] after a trailing LF.    *)
(* ---------------------------------------------------------------------- *)

let is_ws_char (c : char) : bool =
  c = ' ' || c = '\t' || c = '\r'

(** Split one physical line into whitespace-separated token strings.
    Tail-recursive; tokens are fresh substrings. *)
let tokenize_line (s : string) : string list =
  let n = String.length s in
  let rec scan i acc =
    if i >= n then List.rev acc
    else if is_ws_char s.[i] then scan (i + 1) acc
    else
      let start = i in
      let rec word j =
        if j < n && not (is_ws_char s.[j]) then word (j + 1) else j
      in
      let stop = word i in
      scan stop (String.sub s start (stop - start) :: acc)
  in
  scan 0 []

(** Strict decimal natural-number token, mirroring [Util.parse_nat]:
    non-empty and every byte a digit ['0'..'9']. *)
let parse_nat_strict (t : string) : int option =
  let n = String.length t in
  if n = 0 then None
  else
    let rec go i acc =
      if i >= n then Some acc
      else
        let c = t.[i] in
        if c >= '0' && c <= '9' then
          go (i + 1) (acc * 10 + (Char.code c - Char.code '0'))
        else None
    in
    go 0 0

type driver_parse_error = { line : int; msg : string }

exception GraphParse of driver_parse_error

let sys_of_token (t : string) : Lineage_core.sys option =
  if t = "A" then Some Lineage_core.SysA
  else if t = "B" then Some Lineage_core.SysB
  else None

let kind_of_token (t : string) : Lineage_core.kind option =
  if t = "L" then Some Lineage_core.KindLin
  else if t = "X" then Some Lineage_core.KindAlias
  else None

(** Parse a [.lyn] graph directly into the extracted [edge list].
    Edge ids are ordinals of accepted edge lines (0-based); comment
    ([#] first token), blank and [@lineage-merge/1] lines do not
    increment the ordinal -- exactly as [Parse.parse_graph_lines]. *)
let parse_graph_native (text : string) :
    (Lineage_core.graph, driver_parse_error) result =
  let n = String.length text in
  let edges_rev = ref [] in
  let next_eid = ref 0 in
  let handle line ln =
    let toks = tokenize_line line in
    match toks with
    | [] -> ()
    | first :: _ ->
        if String.length first > 0 && first.[0] = '#' then ()
        else if first = "@lineage-merge/1" then ()
        else
          match toks with
          | [ tag; sys_t; u_t; v_t ] ->
              let kind_o = kind_of_token tag in
              let sys_o = sys_of_token sys_t in
              let u_o = parse_nat_strict u_t in
              let v_o = parse_nat_strict v_t in
              begin match kind_o, sys_o, u_o, v_o with
              | Some k, Some s, Some u, Some v ->
                  let e : Lineage_core.edge =
                    { Lineage_core.eid = !next_eid; src = u; dst = v;
                      esys = s; ekind = k }
                  in
                  edges_rev := e :: !edges_rev;
                  incr next_eid
              | None, _, _, _ ->
                  raise (GraphParse
                    { line = ln;
                      msg = "edge tag must be L (lineage) or X (alias)" })
              | _, None, _, _ ->
                  raise (GraphParse
                    { line = ln; msg = "system tag must be A or B" })
              | _, _, None, _ ->
                  raise (GraphParse
                    { line = ln; msg = "invalid source sample id" })
              | _, _, _, None ->
                  raise (GraphParse
                    { line = ln; msg = "invalid target sample id" })
              end
          | _ ->
              raise (GraphParse
                { line = ln;
                  msg = "expected four fields: L|X A|B <src> <dst>" })
  in
  let rec scan i start ln =
    if i >= n then handle (String.sub text start (n - start)) ln
    else if text.[i] = '\n' then begin
      handle (String.sub text start (i - start)) ln;
      scan (i + 1) (i + 1) (ln + 1)
    end else scan (i + 1) start ln
  in
  try
    scan 0 0 1;
    Ok (List.rev !edges_rev)
  with GraphParse e -> Error e

(* ---------------------------------------------------------------------- *)
(* Native certificate parser, mirroring [Parse.parse_cert] and the       *)
(* TOPO / CYCLE body grammars.                                            *)
(* ---------------------------------------------------------------------- *)

(** Numbered physical lines (1-based), same LF segmentation as above.
    Certificates have only a handful of lines (two of them giant), so the
    small line list is cheap. *)
let split_numbered_lines (text : string) : (int * string) list =
  let n = String.length text in
  let acc = ref [] in
  let rec scan i start ln =
    if i >= n then
      acc := (ln, String.sub text start (n - start)) :: !acc
    else if text.[i] = '\n' then begin
      acc := (ln, String.sub text start (i - start)) :: !acc;
      scan (i + 1) (i + 1) (ln + 1)
    end else scan (i + 1) start ln
  in
  scan 0 0 1;
  List.rev !acc

let rec drop_leading_blanks = function
  | (_ln, line) :: rest when tokenize_line line = [] ->
      drop_leading_blanks rest
  | lines -> lines

(** Strict nat-token run with the Coq accumulator orientation
    (file order out).  [ln] is the physical line used in errors. *)
let parse_nat_tokens ln (ts : string list) :
    (int list, driver_parse_error) result =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | t :: rest ->
        match parse_nat_strict t with
        | None -> Error { line = ln; msg = "expected a non-negative integer" }
        | Some v -> go (v :: acc) rest
  in
  go [] ts

(** ORIGIN data: groups of exactly four [node A|B L|X eid]. *)
let parse_origin_groups ln (ts : string list) :
    (Lineage_core.origin list, driver_parse_error) result =
  let rec go (acc : Lineage_core.origin list) = function
    | [] -> Ok (List.rev acc)
    | n_t :: s_t :: k_t :: e_t :: rest ->
        begin match parse_nat_strict n_t, sys_of_token s_t,
                     kind_of_token k_t, parse_nat_strict e_t with
        | Some n, Some s, Some k, Some eid ->
            let o : Lineage_core.origin =
              { Lineage_core.o_node = n; o_sys = s; o_kind = k; o_eid = eid }
            in
            go (o :: acc) rest
        | _ ->
            Error { line = ln;
                    msg = "malformed ORIGIN group (want: node A|L|X eid)" }
        end
    | _ ->
        Error { line = ln; msg = "ORIGIN data must be groups of four tokens" }
  in
  go [] ts

let rec parse_topo_body (lines : (int * string) list) (last_ln : int)
    (topo : int list) (topo_a : int list) (topo_b : int list)
    (origins : Lineage_core.origin list) :
    (Lineage_core.cert, driver_parse_error) result =
  match lines with
  | [] ->
      Error { line = last_ln + 1; msg = "certificate missing END" }
  | (ln, line) :: rest ->
      match tokenize_line line with
      | [] -> parse_topo_body rest ln topo topo_a topo_b origins
      | tag :: vals ->
          if tag = "END" then
            let c : Lineage_core.acyclicCert =
              { Lineage_core.ac_topo = topo; ac_topoA = topo_a;
                ac_topoB = topo_b; ac_origin = origins }
            in
            Ok (Lineage_core.CertTopo c)
          else if tag = "TOPO" then
            match parse_nat_tokens ln vals with
            | Ok ids -> parse_topo_body rest ln ids topo_a topo_b origins
            | Error e -> Error e
          else if tag = "SYS_A" then
            match parse_nat_tokens ln vals with
            | Ok ids -> parse_topo_body rest ln topo ids topo_b origins
            | Error e -> Error e
          else if tag = "SYS_B" then
            match parse_nat_tokens ln vals with
            | Ok ids -> parse_topo_body rest ln topo topo_a ids origins
            | Error e -> Error e
          else if tag = "ORIGIN" then
            match parse_origin_groups ln vals with
            | Ok os -> parse_topo_body rest ln topo topo_a topo_b os
            | Error e -> Error e
          else
            Error { line = ln; msg = "unexpected line in TOPO certificate" }

let rec parse_cycle_body (lines : (int * string) list) (last_ln : int)
    (cyc_rev : int list) :
    (Lineage_core.cert, driver_parse_error) result =
  match lines with
  | [] ->
      Error { line = last_ln + 1; msg = "certificate missing END" }
  | (ln, line) :: rest ->
      match tokenize_line line with
      | [] -> parse_cycle_body rest ln cyc_rev
      | tag :: vals ->
          if tag = "END" then
            if cyc_rev = [] then
              Error { line = ln; msg = "cycle certificate has no steps" }
            else
              Ok (Lineage_core.CertCycle (List.rev cyc_rev))
          else if tag = "CYCLE" then
            (* Each CYCLE line contributes its ids in file order; the
               rev-append accumulator yields the concatenation at END,
               matching Parse.parse_cycle_body. *)
            match parse_nat_tokens ln vals with
            | Ok ids ->
                parse_cycle_body rest ln (List.rev_append ids cyc_rev)
            | Error e -> Error e
          else
            Error { line = ln; msg = "unexpected line in CYCLE certificate" }

let parse_cert_native (text : string) :
    (Lineage_core.cert, driver_parse_error) result =
  match drop_leading_blanks (split_numbered_lines text) with
  | [] -> Error { line = 1; msg = "empty certificate" }
  | (hl, hline) :: after_header ->
      match tokenize_line hline with
      | [ h ] when h = "LYNCERT/1" ->
          begin match drop_leading_blanks after_header with
          | [] -> Error { line = 2; msg = "certificate missing KIND line" }
          | (kl, kline) :: after_kind ->
              match tokenize_line kline with
              | [ kt; kv ] ->
                  if kt <> "KIND" then
                    Error { line = kl;
                            msg = "second certificate line must be KIND TOPO|CYCLE" }
                  else if kv = "TOPO" then
                    parse_topo_body after_kind kl [] [] [] []
                  else if kv = "CYCLE" then
                    parse_cycle_body after_kind kl []
                  else
                    Error { line = kl;
                            msg = "certificate KIND must be TOPO or CYCLE" }
              | _ -> Error { line = kl; msg = "malformed KIND line" }
          end
      | [ _h ] ->
          Error { line = hl; msg = "certificate header must be LYNCERT/1" }
      | _ ->
          Error { line = hl; msg = "malformed certificate header" }

(* ---------------------------------------------------------------------- *)
(* Canonical certificate serialization (streamed, constant memory).      *)
(* Grammar/order identical to Emit.v; single spaces instead of the        *)
(* emitter's trailing spaces, which every grammar parser accepts.          *)
(* ---------------------------------------------------------------------- *)

let sys_tag : Lineage_core.sys -> string = function
  | Lineage_core.SysA -> "A"
  | Lineage_core.SysB -> "B"

let kind_tag : Lineage_core.kind -> string = function
  | Lineage_core.KindLin -> "L"
  | Lineage_core.KindAlias -> "X"

let write_nats oc ns =
  List.iter (fun n ->
    output_char oc ' ';
    output_string oc (string_of_int n)) ns

let write_cycle_cert_file path (steps : int list) =
  let oc = open_out_bin path in
  try
    output_string oc "LYNCERT/1\nKIND CYCLE\nCYCLE";
    write_nats oc steps;
    output_string oc "\nEND\n";
    close_out oc
  with exn ->
    close_out oc;
    raise exn

let write_topo_cert_file path (c : Lineage_core.acyclicCert) =
  let oc = open_out_bin path in
  try
    output_string oc "LYNCERT/1\nKIND TOPO\nTOPO";
    write_nats oc c.Lineage_core.ac_topo;
    output_string oc "\nSYS_A";
    write_nats oc c.Lineage_core.ac_topoA;
    output_string oc "\nSYS_B";
    write_nats oc c.Lineage_core.ac_topoB;
    output_string oc "\nORIGIN";
    List.iter (fun o ->
      output_char oc ' '; output_string oc (string_of_int o.Lineage_core.o_node);
      output_char oc ' '; output_string oc (sys_tag o.Lineage_core.o_sys);
      output_char oc ' '; output_string oc (kind_tag o.Lineage_core.o_kind);
      output_char oc ' '; output_string oc (string_of_int o.Lineage_core.o_eid))
      c.Lineage_core.ac_origin;
    output_string oc "\nEND\n";
    close_out oc
  with exn ->
    close_out oc;
    raise exn

let print_graph_parse_error (e : driver_parse_error) : unit =
  Printf.printf "LYN PARSE ERROR\nLINE %d\nMESSAGE %s\n%!" e.line e.msg

let print_cert_parse_error (e : driver_parse_error) : unit =
  Printf.printf "LYN CERTIFICATE PARSE ERROR\nLINE %d\nMESSAGE %s\n%!"
    e.line e.msg

(* ---------------------------------------------------------------------- *)
(* Commands                                                               *)
(* ---------------------------------------------------------------------- *)

let cmd_decide args =
  let graph_path = ref None in
  let cert_out = ref None in
  let rec parse_args = function
    | [] -> ()
    | "--cert-out" :: p :: rest -> cert_out := Some p; parse_args rest
    | "-o" :: p :: rest -> cert_out := Some p; parse_args rest
    | p :: rest ->
        if !graph_path = None then (graph_path := Some p; parse_args rest)
        else (Printf.eprintf "decide: unexpected extra argument %s\n" p;
              exit 64)
  in
  parse_args args;
  match !graph_path with
  | None -> usage (); exit 64
  | Some gp ->
      let text = read_file gp in
      match parse_graph_native text with
      | Error e -> print_graph_parse_error e; exit 1
      | Ok g ->
          match Lineage_core.produce g with
          | Lineage_core.PR_Error msg ->
              Printf.printf "LYN DECIDE INTERNAL ERROR: %s\n%!"
                (string_of_chars msg);
              exit 1
          | Lineage_core.PR_Cycle steps ->
              print_report (Lineage_core.report_cycle g steps);
              let cert_path =
                match !cert_out with
                | Some p -> p
                | None -> default_cert_path gp "cycle"
              in
              write_cycle_cert_file cert_path steps;
              Printf.printf "CERTIFICATE_WRITTEN %s\n%!" cert_path;
              exit 2
          | Lineage_core.PR_Topo c ->
              print_report (Lineage_core.report_topo g c);
              let cert_path =
                match !cert_out with
                | Some p -> p
                | None -> default_cert_path gp "topo"
              in
              write_topo_cert_file cert_path c;
              Printf.printf "CERTIFICATE_WRITTEN %s\n%!" cert_path;
              exit 0

let cmd_verify args =
  match args with
  | [ gp; cp ] ->
      let gtext = read_file gp in
      let ctext = read_file cp in
      (match parse_graph_native gtext with
       | Error e -> print_graph_parse_error e; exit 1
       | Ok g ->
           match parse_cert_native ctext with
           | Error e -> print_cert_parse_error e; exit 1
           | Ok cert ->
               let accepted = Lineage_core.verify_cert g cert in
               print_report (Lineage_core.report_verify accepted cert);
               exit (if accepted then 0 else 2))
  | _ -> usage (); exit 64

let cmd_refdecide args =
  match args with
  | [ gp ] ->
      let gtext = chars_of_string (read_file gp) in
      let cli = Lineage_core.lyn_refdecide gtext in
      let code, out =
        match cli with
        | Lineage_core.LynFile (code, out, _kind, _text) -> (code, out)
        | Lineage_core.LynPlain (code, out) -> (code, out)
      in
      print_report out;
      exit code
  | _ -> usage (); exit 64

let cmd_selftest () =
  print_report Lineage_core.lyn_selftest;
  exit 0

let cmd_help () =
  print_report Lineage_core.lyn_help;
  exit 0

let main () =
  match Array.to_list Sys.argv with
  | [] -> usage (); exit 64
  | _prog :: args ->
      match args with
      | [] -> usage (); exit 64
      | "help" :: _ | "-h" :: _ | "--help" :: _ -> cmd_help ()
      | [ "selftest" ] -> cmd_selftest ()
      | "decide" :: rest -> cmd_decide rest
      | "verify" :: [ gp; cp ] -> cmd_verify [ gp; cp ]
      | "refdecide" :: [ gp ] -> cmd_refdecide [ gp ]
      | cmd :: _ ->
          Printf.eprintf "lineage: unknown command '%s'\n" cmd;
          usage (); exit 64

let () =
  try main ()
  with Sys_error msg ->
    Printf.eprintf "LYN DRIVER ERROR: %s\n" msg;
    exit 1
  | exn ->
      Printf.eprintf "LYN DRIVER UNEXPECTED ERROR: %s\n"
        (Printexc.to_string exn);
      exit 1
