(** * Certificate text emission and human-readable reports.

    All rendering is over [list ascii] (the extraction representation of Coq
    [string]).  Large lines (the 100k-step CYCLE line and the 100k-group
    ORIGIN line) are built with tail-recursive reverse accumulators so that
    no quadratic [List.app] spine copying and no deep recursion occurs.

    The emitted certificate grammar is exactly the one parsed by
    [Lineage.Parse]:

      LYNCERT/1
      KIND TOPO|CYCLE
      TOPO <ids...>
      SYS_A <ids...>
      SYS_B <ids...>
      ORIGIN <node> <A|B> <L|X> <eid> ...   (groups of four)
      END

    or, for a cycle, one or more [CYCLE <ids...>] lines and [END].
    The emitter writes a single [CYCLE] line in walk order, which the
    parser round-trips exactly (its double reversal is identity for one line).

    ASCII-only source.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lineage.Model.
Require Import Lineage.Util.
Require Import Lineage.Parse.
Require Import Lineage.Check.
Require Import Lineage.Produce.
Import ListNotations.

(** Render [n] as decimal digits (most significant first) and PREPEND the
    result to [acc], i.e. return [digits(n) ++ acc].  Tail-recursive via the
    accumulator carried into the fuel recursion. *)
Fixpoint nat_prepend_go (fuel : nat) (n : nat) (acc : list ascii) : list ascii :=
  match fuel with
  | 0 => digit_char 0 :: acc
  | S f =>
      if Nat.eqb n 0 then acc
      else nat_prepend_go f (nat_div10 n) (digit_char (nat_mod10 n) :: acc)
  end.

Definition nat_prepend (n : nat) (acc : list ascii) : list ascii :=
  if Nat.eqb n 0 then digit_char 0 :: acc
  else nat_prepend_go (S n) n acc.

(** Render a list of nats whose FORWARD order is [ns] but which is supplied
    here already reversed ([ns_rev = List.rev ns]).  Each number is emitted
    followed by one separating space, prepended to [acc] in the right order;
    returns ["n0 n1 ... " ++ acc].  Tail-recursive. *)
Fixpoint emit_nats_prepend (ns_rev : list nat) (acc : list ascii) : list ascii :=
  match ns_rev with
  | [] => acc
  | n :: rest => emit_nats_prepend rest (nat_prepend n (sp :: acc))
  end.

(** Render one ORIGIN group as ["node SYS KIND eid "] prepended to [acc]. *)
Definition emit_origin_group (o : Origin) (acc : list ascii) : list ascii :=
  let a1 := nat_prepend o.(o_eid) (sp :: acc) in
  let a2 := kind_to_chars o.(o_kind) ++ (sp :: a1) in
  let a3 := sys_to_chars o.(o_sys) ++ (sp :: a2) in
  nat_prepend o.(o_node) (sp :: a3).

(** Emit all origin groups; [os_rev] is [List.rev origins]. *)
Fixpoint emit_origins_prepend (os_rev : list Origin) (acc : list ascii)
                              : list ascii :=
  match os_rev with
  | [] => acc
  | o :: rest => emit_origins_prepend rest (emit_origin_group o acc)
  end.

(** Render a complete CYCLE certificate text (forward ASCII list). *)
Definition emit_cycle_cert_chars (c : CycleCert) : list ascii :=
  let steps := c.(cy_steps) in
  let acc_end := str_to_chars "END" ++ [nl] in
  let acc1 := emit_nats_prepend (List.rev steps) (nl :: acc_end) in
  let acc2 := str_to_chars "CYCLE" ++ [sp] ++ acc1 in
  let acc3 := str_to_chars "KIND CYCLE" ++ [nl] ++ acc2 in
  str_to_chars "LYNCERT/1" ++ [nl] ++ acc3.

(** Render a complete TOPO certificate text (forward ASCII list). *)
Definition emit_topo_cert_chars (c : AcyclicCert) : list ascii :=
  let acc_end := str_to_chars "END" ++ [nl] in
  let acc_org0 := emit_origins_prepend (List.rev c.(ac_origin)) (nl :: acc_end) in
  let acc_org := str_to_chars "ORIGIN" ++ [sp] ++ acc_org0 in
  let accB0 := emit_nats_prepend (List.rev c.(ac_topoB)) (nl :: acc_org) in
  let accB := str_to_chars "SYS_B" ++ [sp] ++ accB0 in
  let accA0 := emit_nats_prepend (List.rev c.(ac_topoA)) (nl :: accB) in
  let accA := str_to_chars "SYS_A" ++ [sp] ++ accA0 in
  let accT0 := emit_nats_prepend (List.rev c.(ac_topo)) (nl :: accA) in
  let accT := str_to_chars "TOPO" ++ [sp] ++ accT0 in
  let accK := str_to_chars "KIND TOPO" ++ [nl] ++ accT in
  str_to_chars "LYNCERT/1" ++ [nl] ++ accK.

Definition emit_cert_chars (cert : Cert) : list ascii :=
  match cert with
  | CertCycle c => emit_cycle_cert_chars c
  | CertTopo c => emit_topo_cert_chars c
  end.

(** String versions for the [LynCli] boundary (identity at extraction via
    [Extract.v]; inside Coq they are the ordinary conversions). *)
Definition emit_cycle_cert (c : CycleCert) : string :=
  chars_to_str (emit_cycle_cert_chars c).

Definition emit_topo_cert (c : AcyclicCert) : string :=
  chars_to_str (emit_topo_cert_chars c).

Definition emit_cert (cert : Cert) : string :=
  chars_to_str (emit_cert_chars cert).

(* ===================================================================== *)
(*  Human-readable reports                                                *)
(* ===================================================================== *)

Definition cat_count (es : list Edge) (s : Sys) (k : Kind) : nat :=
  List.length (filter (fun e => sys_eqb e.(esys) s && kind_eqb e.(ekind) k) es).

(** One resolved walk edge as a report line:
    [WALK <i> EID <eid> <L|X>@<A|B> <src> -> <dst>]. *)
Definition emit_walk_edge_chars (i : nat) (e : Edge) : list ascii :=
  str_to_chars "WALK " ++ nat_to_digits i
  ++ str_to_chars " EID " ++ nat_to_digits e.(eid)
  ++ [sp] ++ kind_to_chars e.(ekind) ++ str_to_chars "@"
  ++ sys_to_chars e.(esys)
  ++ [sp] ++ nat_to_digits e.(src)
  ++ str_to_chars " -> " ++ nat_to_digits e.(dst)
  ++ [nl].

Fixpoint emit_walk_lines (i : nat) (es : list Edge) (acc : list ascii)
                         : list ascii :=
  match es with
  | [] => acc
  | e :: rest => emit_walk_lines (S i) rest
                 (acc ++ emit_walk_edge_chars i e)
  end.

(** Counts line: [PROVENANCE_COUNTS LA=n XA=n LB=n XB=n]. *)
Definition emit_counts_line (na xa nb xb : nat) (acc : list ascii) : list ascii :=
  let a0 := nl :: acc in
  let a1 := nat_prepend xb a0 in
  let a2 := str_to_chars "XB=" ++ a1 in
  let a3 := nat_prepend nb (sp :: a2) in
  let a4 := str_to_chars "LB=" ++ a3 in
  let a5 := nat_prepend xa (sp :: a4) in
  let a6 := str_to_chars "XA=" ++ a5 in
  let a7 := nat_prepend na (sp :: a6) in
  str_to_chars "PROVENANCE_COUNTS LA=" ++ a7.

(** Compact cycle report.  For short walks the full resolved, tagged walk is
    printed; for the 100k-edge witness only head/tail samples plus the
    provenance counts (the certificate carries the complete ring). *)
Definition report_cycle_chars (g : Graph) (c : CycleCert) : list ascii :=
  let steps := c.(cy_steps) in
  let nE := List.length g.(g_edges) in
  let nC := List.length steps in
  let head :=
    str_to_chars "LYN LINEAGE MERGE DECISION" ++ [nl]
    ++ str_to_chars "RESULT CYCLE" ++ [nl]
    ++ str_to_chars "INPUT_EDGES " ++ nat_to_digits nE ++ [nl]
    ++ str_to_chars "CYCLE_LENGTH " ++ nat_to_digits nC ++ [nl]
    ++ str_to_chars "CYCLE_STEPS" ++ [sp]
    ++ emit_nats_prepend (List.rev steps) [nl] in
  match resolve_cycle_steps g steps with
  | Some es =>
      let na := cat_count es SysA KindLin in
      let xa := cat_count es SysA KindAlias in
      let nb := cat_count es SysB KindLin in
      let xb := cat_count es SysB KindAlias in
      let counts := emit_counts_line na xa nb xb [] in
      let body :=
        if Nat.leb nC 200 then
          str_to_chars "WALK_BEGIN" ++ [nl]
          ++ emit_walk_lines 0 es []
          ++ str_to_chars "WALK_END" ++ [nl]
        else
          let first3 := List.firstn 3 es in
          let last3 := List.rev (List.firstn 3 (List.rev es)) in
          let startLast := lin_sub nC 3 in
          str_to_chars "WALK_SAMPLE_BEGIN" ++ [nl]
          ++ emit_walk_lines 0 first3 []
          ++ emit_walk_lines startLast last3 []
          ++ str_to_chars "WALK_SAMPLE_END" ++ [nl] in
      head ++ counts ++ body
  | None =>
      head ++ str_to_chars "CYCLE_RESOLVE_FAILED" ++ [nl]
  end.

Definition report_cycle (g : Graph) (c : CycleCert) : string :=
  chars_to_str (report_cycle_chars g c).

(** Compact success report with scale counters and order samples. *)
Definition report_topo_chars (g : Graph) (c : AcyclicCert) : list ascii :=
  let nE := List.length g.(g_edges) in
  let t := c.(ac_topo) in
  let tA := c.(ac_topoA) in
  let tB := c.(ac_topoB) in
  let os := c.(ac_origin) in
  let head8 := List.firstn 8 t in
  let tail8 := List.rev (List.firstn 8 (List.rev t)) in
  str_to_chars "LYN LINEAGE MERGE DECISION" ++ [nl]
  ++ str_to_chars "RESULT TOPO" ++ [nl]
  ++ str_to_chars "INPUT_EDGES " ++ nat_to_digits nE ++ [nl]
  ++ str_to_chars "TOPO_NODES " ++ nat_to_digits (List.length t) ++ [nl]
  ++ str_to_chars "SYS_A_NODES " ++ nat_to_digits (List.length tA) ++ [nl]
  ++ str_to_chars "SYS_B_NODES " ++ nat_to_digits (List.length tB) ++ [nl]
  ++ str_to_chars "ORIGIN_WITNESSES " ++ nat_to_digits (List.length os) ++ [nl]
  ++ str_to_chars "TOPO_HEAD" ++ [sp]
  ++ emit_nats_prepend (List.rev head8) [nl]
  ++ str_to_chars "TOPO_TAIL" ++ [sp]
  ++ emit_nats_prepend (List.rev tail8) [nl]
  ++ str_to_chars "CERTIFICATE_VERIFIED_BY_COQ_CHECKER" ++ [nl].

Definition report_topo (g : Graph) (c : AcyclicCert) : string :=
  chars_to_str (report_topo_chars g c).

Definition report_parse_error (e : ParseError) : string :=
  chars_to_str
    (str_to_chars "LYN PARSE ERROR" ++ [nl]
     ++ str_to_chars "LINE " ++ nat_to_digits e.(pe_line) ++ [nl]
     ++ str_to_chars "MESSAGE " ++ e.(pe_msg) ++ [nl]).

(** Report for a certificate verification invocation.  [accepted] is the
    checker result already computed by the caller. *)
Definition report_verify (accepted : bool) (cert : Cert) : string :=
  if accepted then
    chars_to_str
      (str_to_chars "LYN CERTIFICATE VERIFICATION" ++ [nl]
       ++ str_to_chars "RESULT ACCEPT" ++ [nl]
       ++ match cert with
          | CertCycle c =>
              str_to_chars "KIND CYCLE STEPS "
              ++ nat_to_digits (List.length c.(cy_steps)) ++ [nl]
          | CertTopo c =>
              str_to_chars "KIND TOPO NODES "
              ++ nat_to_digits (List.length c.(ac_topo)) ++ [nl]
          end)
  else
    chars_to_str
      (str_to_chars "LYN CERTIFICATE VERIFICATION" ++ [nl]
       ++ str_to_chars "RESULT REJECT" ++ [nl]
       ++ str_to_chars "the certificate does not satisfy the Coq checker" ++ [nl]).
