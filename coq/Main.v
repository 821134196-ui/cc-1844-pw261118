(** * Top-level Coq entry points for the delivered OCaml binary.

    The OCaml driver ([src/driver.ml]) parses argv and file bytes, converts
    file contents to the extracted [char list] representation of Coq
    [string], and calls the definitions here.  Every entry returns a
    [LynCli]: a human-readable report ([out]) and, for a [decide] success,
    the rendered certificate text ([text]) plus a suggested file kind.
    The [code] field is the process exit code:

      decide: 0 = TOPO certificate emitted (merged graph acyclic),
              2 = CYCLE certificate emitted (ring found),
              1 = input parse error or producer internal failure.
      verify: 0 = certificate accepted by [verify_cert],
              2 = certificate well-formed but rejected,
              1 = graph/certificate parse error.
      selftest / refdecide / help: always 0 for a runnable invocation.

    The three embedded fixtures are the mandatory acceptance shapes
    (alias self-loop, cross-system table cycle, small acyclic chain); the
    same texts are shipped as [examples/*.lyn].  All source text is ASCII.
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
Require Import Lineage.Emit.
Require Import Lineage.RefDecide.
Import ListNotations.

(** Embedded fixture: alias self-loop [X A 7 7] -> edge id 0 -> cycle [0]. *)
Definition fixture_self_loop_chars : list ascii :=
  str_to_chars "@lineage-merge/1" ++ [nl]
  ++ str_to_chars "X A 7 7" ++ [nl].

(** Embedded fixture: closed walk crossing both systems and both kinds:
    eid0 L A 0->1, eid1 X A 1->2, eid2 L B 2->3, eid3 X B 3->0.
    Expected walk order [0;1;2;3]. *)
Definition fixture_cross_table_chars : list ascii :=
  str_to_chars "@lineage-merge/1" ++ [nl]
  ++ str_to_chars "L A 0 1" ++ [nl]
  ++ str_to_chars "X A 1 2" ++ [nl]
  ++ str_to_chars "L B 2 3" ++ [nl]
  ++ str_to_chars "X B 3 0" ++ [nl].

(** Embedded fixture: one acyclic chain crossing the A alias bridge into B. *)
Definition fixture_acyclic_ok_chars : list ascii :=
  str_to_chars "@lineage-merge/1" ++ [nl]
  ++ str_to_chars "L A 0 1" ++ [nl]
  ++ str_to_chars "L A 1 2" ++ [nl]
  ++ str_to_chars "X A 2 3" ++ [nl]
  ++ str_to_chars "L B 3 4" ++ [nl]
  ++ str_to_chars "L B 4 5" ++ [nl]
  ++ str_to_chars "X B 5 6" ++ [nl].

Definition fixture_self_loop_text : string := chars_to_str fixture_self_loop_chars.
Definition fixture_cross_table_text : string := chars_to_str fixture_cross_table_chars.
Definition fixture_acyclic_ok_text : string := chars_to_str fixture_acyclic_ok_chars.

(** [decide]: parse a graph file, run the producer, return report + cert. *)
Definition lyn_decide (text : string) : LynCli :=
  match parse_graph text with
  | PErr e => LynPlain 1 (report_parse_error e)
  | POk g =>
      match produce g with
      | PR_Error msg =>
          LynPlain 1
            (chars_to_str
               (str_to_chars "LYN DECIDE INTERNAL ERROR: "
                ++ str_to_chars msg ++ [nl]))
      | PR_Cycle c => LynFile 2 (report_cycle g c) "cycle" (emit_cycle_cert c)
      | PR_Topo c => LynFile 0 (report_topo g c) "topo" (emit_topo_cert c)
      end
  end.

(** [verify]: parse graph and certificate independently, run the exact
    certified checker. *)
Definition lyn_verify (gtext ctext : string) : LynCli :=
  match parse_graph gtext with
  | PErr e => LynPlain 1 (report_parse_error e)
  | POk g =>
      match parse_cert ctext with
      | PErr e =>
          LynPlain 1
            (chars_to_str
               (str_to_chars "LYN CERTIFICATE PARSE ERROR" ++ [nl]
                ++ str_to_chars "LINE " ++ nat_to_digits e.(pe_line) ++ [nl]
                ++ str_to_chars "MESSAGE " ++ e.(pe_msg) ++ [nl]))
      | POk cert =>
          if verify_cert g cert then
            LynPlain 0 (report_verify true cert)
          else
            LynPlain 2 (report_verify false cert)
      end
  end.

(** [refdecide]: run the naive reference on a (small) graph. *)
Definition lyn_refdecide (text : string) : LynCli :=
  match parse_graph text with
  | PErr e => LynPlain 1 (report_parse_error e)
  | POk g => LynPlain 0 (ref_result_string (ref_decide g))
  end.

(** Run one embedded fixture through the FULL chain: parse -> produce ->
    emit cert text -> parse the cert back -> [verify_cert].  Returns a report
    line fragment list. *)
Definition selftest_one (label : string) (text : string) : list ascii :=
  match parse_graph text with
  | PErr e =>
      str_to_chars "SELFTEST " ++ str_to_chars label
      ++ str_to_chars " FAIL graph-parse line "
      ++ nat_to_digits e.(pe_line) ++ [nl]
  | POk g =>
      match produce g with
      | PR_Error msg =>
          str_to_chars "SELFTEST " ++ str_to_chars label
          ++ str_to_chars " FAIL producer: " ++ str_to_chars msg ++ [nl]
      | PR_Cycle c =>
          let cert_text := emit_cert_chars (CertCycle c) in
          match parse_cert (chars_to_str cert_text) with
          | PErr e =>
              str_to_chars "SELFTEST " ++ str_to_chars label
              ++ str_to_chars " FAIL cert-parse line "
              ++ nat_to_digits e.(pe_line) ++ [nl]
          | POk c2 =>
              if verify_cert g c2 then
                str_to_chars "SELFTEST " ++ str_to_chars label
                ++ str_to_chars " OK CYCLE steps="
                ++ nat_to_digits (List.length c.(cy_steps)) ++ [nl]
              else
                str_to_chars "SELFTEST " ++ str_to_chars label
                ++ str_to_chars " FAIL re-verify rejected cycle" ++ [nl]
          end
      | PR_Topo c =>
          let cert_text := emit_topo_cert_chars c in
          match parse_cert (chars_to_str cert_text) with
          | PErr e =>
              str_to_chars "SELFTEST " ++ str_to_chars label
              ++ str_to_chars " FAIL cert-parse line "
              ++ nat_to_digits e.(pe_line) ++ [nl]
          | POk c2 =>
              if verify_cert g c2 then
                str_to_chars "SELFTEST " ++ str_to_chars label
                ++ str_to_chars " OK TOPO nodes="
                ++ nat_to_digits (List.length c.(ac_topo))
                ++ str_to_chars " origins="
                ++ nat_to_digits (List.length c.(ac_origin)) ++ [nl]
              else
                str_to_chars "SELFTEST " ++ str_to_chars label
                ++ str_to_chars " FAIL re-verify rejected topo" ++ [nl]
          end
      end
  end.

Definition lyn_selftest : string :=
  chars_to_str
    (str_to_chars "LYN LINEAGE SELFTEST" ++ [nl]
     ++ selftest_one "self_loop" fixture_self_loop_text
     ++ selftest_one "cross_table" fixture_cross_table_text
     ++ selftest_one "acyclic_ok" fixture_acyclic_ok_text
     ++ str_to_chars "SELFTEST DONE" ++ [nl]).

Definition lyn_help : string :=
  chars_to_str
    (str_to_chars
       "lineage - certified two-system lineage merge decision" ++ [nl]
     ++ str_to_chars "usage:" ++ [nl]
     ++ str_to_chars "  lineage decide <graph.lyn> [--cert-out <file>]" ++ [nl]
     ++ str_to_chars "      decide merged graph; write TOPO/CYCLE certificate" ++ [nl]
     ++ str_to_chars "  lineage verify <graph.lyn> <cert.lyncert>" ++ [nl]
     ++ str_to_chars "      independently check a certificate with the Coq checker" ++ [nl]
     ++ str_to_chars "  lineage refdecide <graph.lyn>" ++ [nl]
     ++ str_to_chars "      run the naive list-based reference decider" ++ [nl]
     ++ str_to_chars "  lineage selftest" ++ [nl]
     ++ str_to_chars "      run the built-in fixture round trips" ++ [nl]
     ++ str_to_chars "  lineage help" ++ [nl]).
