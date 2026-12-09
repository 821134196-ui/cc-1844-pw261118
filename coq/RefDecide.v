(** * Naive reference decision procedure (small-fixture cross-check).

    This module is intentionally written in the most direct list-scanning
    style: repeated scans for zero-indegree nodes (Kahn) and a greedy
    first-edge forward walk with a visited-node list for cycle extraction.
    It is NOT used by the 100k-edge path (the certified binary uses the
    AVL-map producer in [Lineage.Produce]); the [refdecide] CLI command runs
    it on the small bundled examples so the optimized producer's answer can
    be cross-checked against an obviously-readable implementation inside the
    same extracted Coq binary.  The external Python oracle
    ([tools/lineage_ref.py]) is a second, independent implementation.

    ASCII-only source.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lineage.Model.
Require Import Lineage.Util.
Import ListNotations.

(** Distinct nodes in sorted order (insertion sort is fine for the tiny
    reference inputs). *)
Definition ref_nodes (g : Graph) : list Id := node_set_sorted g.

Fixpoint list_contains_nat (l : list nat) (x : nat) : bool :=
  match l with
  | [] => false
  | y :: ys => Nat.eqb x y || list_contains_nat ys x
  end.

(** Does [u] have an incoming edge whose source is not yet in [done]?
    Edges are scanned in input order. *)
Fixpoint has_open_incoming (es : list Edge) (done : list Id) (u : Id) : bool :=
  match es with
  | [] => false
  | e :: r =>
      (Nat.eqb e.(dst) u && negb (list_contains_nat done e.(src)))
      || has_open_incoming r done u
  end.

(** First sorted node that is not done and has no open incoming edge. *)
Definition find_zero_node (nodes : list Id) (es : list Edge)
                           (done : list Id) : option Id :=
  List.find
    (fun u => negb (list_contains_nat done u)
              && negb (has_open_incoming es done u))
    nodes.

(** Naive Kahn with explicit fuel.  Returns the topo order when every node
    is emitted; [None] means a cycle (or fuel exhaustion, impossible at the
    chosen slack). *)
Fixpoint ref_kahn (fuel : nat) (nodes : list Id) (es : list Edge)
                  (done : list Id) (topo_rev : list Id) : option (list Id) :=
  match fuel with
  | 0 => None
  | S f =>
      match find_zero_node nodes es done with
      | None =>
          if Nat.eqb (List.length topo_rev) (List.length nodes)
          then Some (List.rev topo_rev)
          else None
      | Some u => ref_kahn f nodes es (u :: done) (u :: topo_rev)
      end
  end.

(** First outgoing edge of [u] in input (edge-list) order. *)
Fixpoint ref_first_out (es : list Edge) (u : Id) : option Edge :=
  match es with
  | [] => None
  | e :: r =>
      if Nat.eqb e.(src) u then Some e else ref_first_out r u
  end.

Fixpoint ref_index_of (l : list Id) (x : Id) (i : nat) : option nat :=
  match l with
  | [] => None
  | y :: ys =>
      if Nat.eqb y x then Some i else ref_index_of ys x (S i)
  end.

(** Greedy forward walk.  [vis] is the forward node sequence (v0, ..., vm),
    [steps] the eids of the m edges traversed so far in order.  When the
    chosen edge reaches a node [v_k] already in [vis], the closed walk is
    [steps[k..]] followed by the chosen edge id. *)
Fixpoint ref_walk (fuel : nat) (es : list Edge) (cur : Id)
                  (vis : list Id) (steps : list nat) : option (list nat) :=
  match fuel with
  | 0 => None
  | S f =>
      match ref_first_out es cur with
      | None => None
      | Some e =>
          if list_contains_nat vis e.(dst) then
            match ref_index_of vis e.(dst) 0 with
            | Some k => Some (List.skipn k steps ++ [e.(eid)])
            | None => None
            end
          else
            ref_walk f es e.(dst) (vis ++ [e.(dst)])
                     (steps ++ [e.(eid)])
      end
  end.

(** Try every sorted node as the walk start until a repeat yields a cycle. *)
Fixpoint ref_try_starts (starts : list Id) (es : list Edge)
                         : option (list nat) :=
  match starts with
  | [] => None
  | s :: ss =>
      match ref_walk (S (S (List.length starts))) es s [s] [] with
      | Some cyc => Some cyc
      | None => ref_try_starts ss es
      end
  end.

Inductive RefResult : Type :=
  | RefTopo  (t : list Id)
  | RefCycle (steps : list nat)
  | RefFail  (msg : string).

(** Reference decision on a parsed graph. *)
Definition ref_decide (g : Graph) : RefResult :=
  let nodes := ref_nodes g in
  match ref_kahn (S (S (List.length nodes))) nodes g.(g_edges) [] [] with
  | Some t => RefTopo t
  | None =>
      match ref_try_starts nodes g.(g_edges) with
      | Some steps => RefCycle steps
      | None => RefFail "reference cycle search failed"
      end
  end.

(** Tiny forward renderer for the reference CLI line (small inputs only).
    Each number is followed by one separating space, matching the house
    style of [Emit.emit_nats_prepend] (e.g. [REF RESULT CYCLE 0 1 2 3 ]). *)
Fixpoint render_nats_sp (ns : list nat) : list ascii :=
  match ns with
  | [] => []
  | n :: rest => nat_to_digits n ++ [sp] ++ render_nats_sp rest
  end.

Definition ref_result_chars (r : RefResult) : list ascii :=
  match r with
  | RefTopo t =>
      str_to_chars "REF RESULT TOPO" ++ [sp] ++ render_nats_sp t ++ [nl]
  | RefCycle s =>
      str_to_chars "REF RESULT CYCLE" ++ [sp] ++ render_nats_sp s ++ [nl]
  | RefFail m => str_to_chars "REF RESULT FAIL " ++ str_to_chars m ++ [nl]
  end.

Definition ref_result_string (r : RefResult) : string :=
  chars_to_str (ref_result_chars r).
