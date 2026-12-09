(** * Parsing of the [.lyn] lineage-merge input format and of the
    machine-readable certificate format emitted by [Emit].

    The parser is written directly over ASCII character lists (which is how
    Coq [string] extracts to OCaml [char list]), so the extracted executable
    handles 100k-edge files without quadratic string operations.  Every
    malformed input yields a structured [ParseError] with a physical line
    number instead of a crash.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lineage.Model.
Require Import Lineage.Util.
Import ListNotations.

Record ParseError : Type := mkPE { pe_line : nat; pe_msg : list ascii }.

Inductive PRes (A : Type) : Type :=
  | POk  (a : A)
  | PErr (e : ParseError).

(** The parameter [A] is inferred from the expected [PRes A] type at every
    use site, so callers write [POk x] / [PErr e]. *)
Arguments POk {A} _.
Arguments PErr {A} _.

Definition perr {A : Type} (lineno : nat) (msg : string) : PRes A :=
  PErr (mkPE lineno (str_to_chars msg)).

(** Split text into physical lines, accumulating each line in reverse. *)
Fixpoint collect_lines (cs : list ascii) (cur_rev : list ascii)
                       (lines_rev : list (list ascii)) : list (list ascii) :=
  match cs with
  | [] => List.rev (List.rev cur_rev :: lines_rev)
  | c :: rest =>
      if Ascii.eqb c nl then
        collect_lines rest [] (List.rev cur_rev :: lines_rev)
      else
        collect_lines rest (c :: cur_rev) lines_rev
  end.

Definition lines_of_text (text : string) : list (list ascii) :=
  collect_lines (str_to_chars text) [] [].

Definition is_ws (c : ascii) : bool :=
  Ascii.eqb c sp || Ascii.eqb c (Ascii.ascii_of_nat 9)  (* tab *)
  || Ascii.eqb c (Ascii.ascii_of_nat 13).              (* CR *)

(** Split a line into whitespace-separated tokens. *)
Fixpoint tokenize_go (cs : list ascii) (cur_rev : list ascii)
                     (toks_rev : list (list ascii)) : list (list ascii) :=
  match cs with
  | [] =>
      match cur_rev with
      | [] => List.rev toks_rev
      | _ => List.rev (List.rev cur_rev :: toks_rev)
      end
  | c :: rest =>
      if is_ws c then
        match cur_rev with
        | [] => tokenize_go rest [] toks_rev
        | _ => tokenize_go rest [] (List.rev cur_rev :: toks_rev)
        end
      else
        tokenize_go rest (c :: cur_rev) toks_rev
  end.

Definition tokenize_line (line : list ascii) : list (list ascii) :=
  tokenize_go line [] [].

Definition is_comment_token (t : list ascii) : bool :=
  match t with
  | [] => false
  | c :: _ => Ascii.eqb c hash_c
  end.

Definition sys_of_token (t : list ascii) : option Sys :=
  if ascii_list_eqb t (sys_to_chars SysA) then Some SysA
  else if ascii_list_eqb t (sys_to_chars SysB) then Some SysB
  else None.

Definition kind_of_token (t : list ascii) : option Kind :=
  if ascii_list_eqb t (kind_to_chars KindLin) then Some KindLin
  else if ascii_list_eqb t (kind_to_chars KindAlias) then Some KindAlias
  else None.

Definition header_token : list ascii := str_to_chars "@lineage-merge/1".
Definition cert_header_token : list ascii := str_to_chars "LYNCERT/1".
Definition kind_topo_token : list ascii := str_to_chars "TOPO".
Definition kind_cycle_token : list ascii := str_to_chars "CYCLE".
Definition tag_kind_token : list ascii := str_to_chars "KIND".
Definition tag_topo_token : list ascii := str_to_chars "TOPO".
Definition tag_sysA_token : list ascii := str_to_chars "SYS_A".
Definition tag_sysB_token : list ascii := str_to_chars "SYS_B".
Definition tag_origin_token : list ascii := str_to_chars "ORIGIN".
Definition tag_cycle_token : list ascii := str_to_chars "CYCLE".
Definition tag_end_token : list ascii := str_to_chars "END".
Definition tag_L_token : list ascii := str_to_chars "L".
Definition tag_X_token : list ascii := str_to_chars "X".

Fixpoint parse_nat_tokens (ts : list (list ascii)) (lineno : nat)
                          (acc : list nat) : PRes (list nat) :=
  match ts with
  | [] => POk (List.rev acc)
  | t :: rest =>
      match parse_nat t with
      | Some n => parse_nat_tokens rest lineno (n :: acc)
      | None => perr lineno "expected a non-negative integer"
      end
  end.

(** Parse ORIGIN data as groups of four tokens: node sys kind eid. *)
Fixpoint parse_origin_groups (ts : list (list ascii)) (lineno : nat)
                             (acc : list Origin) : PRes (list Origin) :=
  match ts with
  | [] => POk (List.rev acc)
  | nT :: sT :: kT :: eT :: rest =>
      match parse_nat nT, sys_of_token sT, kind_of_token kT, parse_nat eT with
      | Some n, Some s, Some k, Some e =>
          parse_origin_groups rest lineno (mkOrigin n s k e :: acc)
      | _, _, _, _ => perr lineno "malformed ORIGIN group (want: node A|L|X eid)"
      end
  | _ => perr lineno "ORIGIN data must be groups of four tokens"
  end.

(** Parse a [.lyn] graph file.  See README for the grammar. *)
Fixpoint parse_graph_lines (lines : list (list ascii)) (lineno : nat)
                           (edges_rev : list Edge) (next_eid : nat) : PRes Graph :=
  match lines with
  | [] => POk (mkGraph (List.rev edges_rev))
  | line :: rest =>
      let toks := tokenize_line line in
      match toks with
      | [] => parse_graph_lines rest (S lineno) edges_rev next_eid
      | t :: _ =>
          if is_comment_token t then
            parse_graph_lines rest (S lineno) edges_rev next_eid
          else if ascii_list_eqb t header_token then
            parse_graph_lines rest (S lineno) edges_rev next_eid
          else
            match toks with
            | [tag; sysT; uT; vT] =>
                let kindO :=
                  if ascii_list_eqb tag tag_L_token then Some KindLin
                  else if ascii_list_eqb tag tag_X_token then Some KindAlias
                  else None in
                match kindO, sys_of_token sysT, parse_nat uT, parse_nat vT with
                | Some k, Some s, Some u, Some v =>
                    let e := mkEdge next_eid u v s k in
                    parse_graph_lines rest (S lineno) (e :: edges_rev) (S next_eid)
                | None, _, _, _ =>
                    perr lineno "edge tag must be L (lineage) or X (alias)"
                | _, None, _, _ =>
                    perr lineno "system tag must be A or B"
                | _, _, None, _ => perr lineno "invalid source sample id"
                | _, _, _, None => perr lineno "invalid target sample id"
                end
            | _ => perr lineno "expected four fields: L|X A|B <src> <dst>"
            end
      end
  end.

Definition parse_graph (text : string) : PRes Graph :=
  parse_graph_lines (lines_of_text text) 1 [] 0.

(** Drop blank lines (certificates carry no comments). *)
Fixpoint skip_blank (lines : list (list ascii)) : list (list ascii) :=
  match lines with
  | [] => []
  | l :: rest => match tokenize_line l with [] => skip_blank rest | _ => lines end
  end.

(** Parse the body of a TOPO certificate after the KIND line.  Each section
    tag occurs once (as emitted by [Emit]). *)
Fixpoint parse_topo_body (lines : list (list ascii)) (lineno : nat)
                         (topo topoA topoB : list Id)
                         (origins : list Origin) : PRes Cert :=
  match lines with
  | [] => PErr (mkPE lineno (str_to_chars "certificate missing END"))
  | line :: rest =>
      match tokenize_line line with
      | [] => parse_topo_body rest (S lineno) topo topoA topoB origins
      | tag :: vals =>
          if ascii_list_eqb tag tag_end_token then
            POk (CertTopo (mkAcyclicCert topo topoA topoB origins))
          else if ascii_list_eqb tag tag_topo_token then
            match parse_nat_tokens vals lineno [] with
            | POk ids => parse_topo_body rest (S lineno) ids topoA topoB origins
            | PErr e => PErr e
            end
          else if ascii_list_eqb tag tag_sysA_token then
            match parse_nat_tokens vals lineno [] with
            | POk ids => parse_topo_body rest (S lineno) topo ids topoB origins
            | PErr e => PErr e
            end
          else if ascii_list_eqb tag tag_sysB_token then
            match parse_nat_tokens vals lineno [] with
            | POk ids => parse_topo_body rest (S lineno) topo topoA ids origins
            | PErr e => PErr e
            end
          else if ascii_list_eqb tag tag_origin_token then
            match parse_origin_groups vals lineno [] with
            | POk os => parse_topo_body rest (S lineno) topo topoA topoB os
            | PErr e => PErr e
            end
          else perr lineno "unexpected line in TOPO certificate"
      end
  end.

(** Parse the body of a CYCLE certificate after the KIND line. *)
Fixpoint parse_cycle_body (lines : list (list ascii)) (lineno : nat)
                          (cyc : list nat) : PRes Cert :=
  match lines with
  | [] => PErr (mkPE lineno (str_to_chars "certificate missing END"))
  | line :: rest =>
      match tokenize_line line with
      | [] => parse_cycle_body rest (S lineno) cyc
      | tag :: vals =>
          if ascii_list_eqb tag tag_end_token then
            match cyc with
            | [] => perr lineno "cycle certificate has no steps"
            | _ => POk (CertCycle (mkCycleCert (List.rev cyc)))
            end
          else if ascii_list_eqb tag tag_cycle_token then
            match parse_nat_tokens vals lineno [] with
            | POk ids => parse_cycle_body rest (S lineno) (List.rev ids ++ cyc)
            | PErr e => PErr e
            end
          else perr lineno "unexpected line in CYCLE certificate"
      end
  end.

Definition parse_cert (text : string) : PRes Cert :=
  let lines := skip_blank (lines_of_text text) in
  match lines with
  | [] => PErr (mkPE 1 (str_to_chars "empty certificate"))
  | hdr :: rest1 =>
      match tokenize_line hdr with
      | [h] =>
          if ascii_list_eqb h cert_header_token then
            match skip_blank rest1 with
            | [] => PErr (mkPE 2 (str_to_chars "certificate missing KIND line"))
            | kindline :: rest2 =>
                match tokenize_line kindline with
                | [kt; kv] =>
                    if ascii_list_eqb kt tag_kind_token then
                      if ascii_list_eqb kv kind_topo_token then
                        parse_topo_body rest2 3 [] [] [] []
                      else if ascii_list_eqb kv kind_cycle_token then
                        parse_cycle_body rest2 3 []
                      else perr 2 "certificate KIND must be TOPO or CYCLE"
                    else perr 2 "second certificate line must be KIND TOPO|CYCLE"
                | _ => perr 2 "malformed KIND line"
                end
            end
          else PErr (mkPE 1 (str_to_chars "certificate header must be LYNCERT/1"))
      | _ => PErr (mkPE 1 (str_to_chars "malformed certificate header"))
      end
  end.
