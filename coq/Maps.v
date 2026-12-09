(** * Efficient maps over natural-number keys, used by the executable
    checker and producer.  [FMapAVL] is a fully Coq-certified AVL map;
    under extraction with [nat] -> OCaml [int] it gives logarithmic
    lookups and comfortably handles 100k edges within 128 MiB. *)
Require Import Coq.Lists.List.
Require Import Coq.FSets.FMapAVL.
Require Import Coq.FSets.FMapFacts.
Require Import Coq.Structures.OrderedTypeEx.
Require Import Lineage.Model.
Import ListNotations.

Module NatMap := FMapAVL.Make(Nat_as_OT).
Module NatMapF := FMapFacts.Facts(NatMap).

(** Map from edge id to edge, built from the graph edge list. *)
Definition edge_map (g : Graph) : NatMap.t Edge :=
  List.fold_left (fun m e => NatMap.add e.(eid) e m)
                 g.(g_edges) (NatMap.empty Edge).

(** Map from node id to its FIRST position in a claimed topological order.
    First-occurrence semantics matches the specification [position_in]
    exactly (the checker also requires set-coverage, and the producer emits
    duplicate-free orders). *)
Fixpoint rank_first_go (i : nat) (t : list Id) (m : NatMap.t nat) : NatMap.t nat :=
  match t with
  | [] => m
  | x :: xs =>
      rank_first_go (S i) xs
        (if NatMap.mem x m then m else NatMap.add x i m)
  end.

Definition build_rank (t : list Id) : NatMap.t nat :=
  rank_first_go 0 t (NatMap.empty nat).

(** Set of node ids (map to [unit]). *)
Definition node_set_map (l : list Id) : NatMap.t unit :=
  List.fold_left (fun m x => NatMap.add x tt m) l (NatMap.empty unit).
