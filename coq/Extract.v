(** * Extraction configuration for the delivered OCaml binary.

    Compiling this file with

      coqc -q -R coq Lineage coq/Extract.v

    writes [build/lineage_core.ml] and [build/lineage_core.mli]: the exact
    extracted Coq development (parser, certified checker, AVL producer,
    emitter, naive reference, CLI entries).  [src/driver.ml] is linked
    against it by the Makefile.

    The directives below only replace representation-level constants with
    equivalent native OCaml operations; the logical definitions and all
    proofs in [Check.v] are untouched and remain the trusted certificate
    argument.  [nat] maps to OCaml [int] (all counters are far below
    [max_int] for the 100k-edge target), and Coq [string]/[list ascii] map
    to OCaml [char list] via ExtrOcamlString/Char.  The identity realizers
    for [str_to_chars]/[chars_to_str] are valid because under these
    directives Coq [string] and [list ascii] are the SAME OCaml type.

    ASCII-only source.
*)
Require Import Coq.Lists.List.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Coq.extraction.Extraction.
Require Import Coq.extraction.ExtrOcamlBasic.
Require Import Coq.extraction.ExtrOcamlNatInt.
Require Import Coq.extraction.ExtrOcamlString.
Require Import Coq.extraction.ExtrOcamlChar.
Require Import Lineage.Main.

(** Character code / rendering: direct native char operations. *)
Extract Constant Lineage.Util.ascii_code => "Char.code".
Extract Constant Lineage.Util.digit_char => "fun d -> Char.chr (48 + d)".
Extract Constant Lineage.Util.nl => "Char.chr 10".
Extract Constant Lineage.Util.sp => "Char.chr 32".
Extract Constant Lineage.Util.hash_c => "Char.chr 35".
Extract Constant Lineage.Util.colon_c => "Char.chr 58".
Extract Constant Lineage.Util.dash_c => "Char.chr 45".
Extract Constant Lineage.Util.bracket_l => "Char.chr 91".
Extract Constant Lineage.Util.bracket_r => "Char.chr 93".

(** Decimal arithmetic used by the digit renderer: native int ops instead
    of the unary [Nat.div]/[Nat.modulo] extraction path. *)
Extract Constant Lineage.Util.nat_mod10 => "fun n -> n mod 10".
Extract Constant Lineage.Util.nat_div10 => "fun n -> n / 10".

(** Cycle-suffix arithmetic. *)
Extract Constant Lineage.Produce.lin_sub => "fun a b -> max 0 (a - b)".

(** [string] <-> [list ascii] are the same [char list] representation after
    the String/Char extraction directives; avoid full-list copies. *)
Extract Constant Lineage.Util.str_to_chars => "fun x -> x".
Extract Constant Lineage.Util.chars_to_str => "fun x -> x".

(** Efficient list primitives.  The Coq definitions of [List.rev] and
    [List.app] extract to naive recursions: [List.rev] is the quadratic
    [rev l' ++ [x]] and the extracted [app] copies its first argument.
    Several 100k-edge paths reverse large lists (line collection over the
    giant certificate lines, cycle-step resolution, Kahn order, origin and
    number rendering).  Replace these constants with observationally
    equivalent tail-recursive OCaml realizers; [List.map]/[List.filter]/
    [List.length] get tail-recursive versions too so 100k-element lists
    do not create 100k-deep OCaml call stacks.  These are representation
    only: the Coq definitions, the checker and every proof are unchanged. *)
Extract Constant List.rev => "List.rev".
Extract Constant List.app => "fun l m -> List.rev_append (List.rev l) m".
Extract Constant List.map =>
  "fun f l -> let rec go acc = function [] -> List.rev acc | x :: xs -> go (f x :: acc) xs in go [] l".
Extract Constant List.filter =>
  "fun p l -> let rec go acc = function [] -> List.rev acc | x :: xs -> go (if p x then x :: acc else acc) xs in go [] l".
Extract Constant List.length =>
  "fun l -> let rec go n = function [] -> n | _ :: xs -> go (n + 1) xs in go 0 l".

(** Entry points exposed to the hand-written driver. *)
Extraction "build/lineage_core"
  lyn_decide
  lyn_verify
  lyn_refdecide
  lyn_selftest
  lyn_help.
