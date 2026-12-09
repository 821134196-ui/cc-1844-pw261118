(** * Shared utilities: tiny sorting, text/number helpers.

    The Coq development is the certified artifact.  This module contains
    only elementary, obviously-correct list/text helpers used by the parser,
    the certificate checker and the producer.  Number-to-string and
    char-code helpers are additionally realized by efficient native OCaml
    operations at extraction time (see [Extract.v]); inside Coq they keep
    their ordinary [Nat] / [Ascii] meaning, so [vm_compute] tests are valid.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Import ListNotations.

Definition Id := nat.

(** Boolean equality for natural-number lists. *)
Fixpoint nat_list_eqb (l1 l2 : list nat) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => Nat.eqb x y && nat_list_eqb xs ys
  | _, _ => false
  end.

(** Adjacent-duplicate removal, intended for sorted (non-decreasing) lists.
    For a sorted list this keeps exactly one copy of each value. *)
Fixpoint dedup_adj_sorted (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: xs =>
      match dedup_adj_sorted xs with
      | [] => [x]
      | y :: ys => if Nat.eqb x y then y :: ys else x :: y :: ys
      end
  end.

(** Insertion of [x] into a sorted list with comparator [le].  Structural
    recursion on the list tail. *)
Fixpoint insert_nat (le : nat -> nat -> bool) (x : nat) (l : list nat) : list nat :=
  match l with
  | [] => [x]
  | y :: ys =>
      if le x y then x :: y :: ys
      else y :: insert_nat le x ys
  end.

(** Insertion sort.  Only used for small presentation/test lists; the
    100k-edge producer orders nodes via certified AVL maps and Kahn's
    algorithm instead. *)
Fixpoint insert_sort_nat (le : nat -> nat -> bool) (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: xs => insert_nat le x (insert_sort_nat le xs)
  end.

Definition nat_sort (l : list nat) : list nat := insert_sort_nat Nat.leb l.

(** Character helpers (Coq-level definitions; native realizers at extraction). *)
Definition ascii_code (c : ascii) : nat := Ascii.nat_of_ascii c.

Definition digit_char (d : nat) : ascii := Ascii.ascii_of_nat (48 + d).

(** Decimal digit arithmetic, isolated so [Extract.v] can realize these two
    constants with native OCaml division/modulo for the 100k-edge run.
    Inside Coq they are the ordinary certified [Nat] operations. *)
Definition nat_mod10 (n : nat) : nat := Nat.modulo n 10.

Definition nat_div10 (n : nat) : nat := Nat.div n 10.

(** Render a positive natural as decimal digits, most significant first,
    with no leading zero.  [fuel] bounds the structural recursion. *)
Fixpoint nat_to_digits_go (fuel : nat) (n : nat) : list ascii :=
  match fuel with
  | 0 => [digit_char 0]
  | S f =>
      if Nat.eqb n 0 then []
      else nat_to_digits_go f (nat_div10 n)
             ++ [digit_char (nat_mod10 n)]
  end.

Definition nat_to_digits (n : nat) : list ascii :=
  if Nat.eqb n 0 then [digit_char 0]
  else nat_to_digits_go (S n) n.

(** Parse a list of decimal digits into a natural number.  Fails on empty
    input or on any non-digit character. *)
Fixpoint digits_to_nat (cs : list ascii) (acc : nat) : option nat :=
  match cs with
  | [] => Some acc
  | c :: rest =>
      let code := ascii_code c in
      if (48 <=? code) && (code <=? 57) then
        digits_to_nat rest (acc * 10 + (code - 48))
      else None
  end.

Definition parse_nat (cs : list ascii) : option nat :=
  match cs with
  | [] => None
  | _ => digits_to_nat cs 0
  end.

(** Equality of ASCII lists. *)
Fixpoint ascii_list_eqb (l1 l2 : list ascii) : bool :=
  match l1, l2 with
  | [], [] => true
  | c1 :: t1, c2 :: t2 => Ascii.eqb c1 c2 && ascii_list_eqb t1 t2
  | _, _ => false
  end.

(** Convert a Coq [string] to the underlying ASCII list. *)
Definition str_to_chars (s : string) : list ascii := String.list_ascii_of_string s.

Definition chars_to_str (cs : list ascii) : string := String.string_of_list_ascii cs.

(** Append a rendered nat to an ASCII accumulator. *)
Definition append_nat (acc : list ascii) (n : nat) : list ascii :=
  acc ++ nat_to_digits n.

Definition append_str (acc : list ascii) (s : string) : list ascii :=
  acc ++ str_to_chars s.

Definition append_char (acc : list ascii) (c : ascii) : list ascii := acc ++ [c].

Definition nl : ascii := Ascii.ascii_of_nat 10.
Definition sp : ascii := Ascii.ascii_of_nat 32.
Definition hash_c : ascii := Ascii.ascii_of_nat 35.
Definition colon_c : ascii := Ascii.ascii_of_nat 58.
Definition dash_c : ascii := Ascii.ascii_of_nat 45.
Definition bracket_l : ascii := Ascii.ascii_of_nat 91.
Definition bracket_r : ascii := Ascii.ascii_of_nat 93.
