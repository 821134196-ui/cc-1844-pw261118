(** * Fast executable producer: decision + certificate construction.

    Given a parsed [Graph] this module

    1. builds AVL maps for indegrees, outgoing adjacency, incoming adjacency
       and the node set in a single fold over the edge list;
    2. runs an iterative stack-based Kahn topological sort (fuel bounded,
       tail-recursive, heap-allocated queues) -- safe for 100k edges under
       extraction to OCaml [int];
    3. if every node is emitted, builds independent topological orders for
       [SysA] and [SysB] lineage subgraphs and one provenance [Origin] per
       merged topo node, then assembles an [AcyclicCert];
    4. otherwise extracts a closed walk by a deterministic backward
       incoming-edge walk with a node-position map (every residual node has
       a residual incoming edge), yielding a [CycleCert] whose step list is
       in verified walk order;
    5. runs the SAME certified checker [verify_cert] on every produced
       certificate as a runtime self-check.  A producer bug therefore turns
       into [PR_Error] instead of a rejected/missing certificate.

    This module contains no proof obligations: correctness of the emitted
    certificates is established by [Lineage.Check] and enforced again by the
    independent [verify] command in the delivered binary.  All recursions are
    structural on lists or on explicit fuel and are tail calls in the
    extracted OCaml.

    ASCII-only source (toolchain lexer constraint).
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lineage.Model.
Require Import Lineage.Maps.
Require Import Lineage.Util.
Require Import Lineage.Check.
Import ListNotations.

(** A small subtraction with a native OCaml realizer (see [Extract.v]);
    keeps cycle-suffix arithmetic off the unary [Nat.sub] extraction path. *)
Definition lin_sub (a b : nat) : nat := Nat.sub a b.

(** All mutable-by-construction indexes of the graph in one record.
    [pm_out] maps a source to [(dst, eid)] pairs; [pm_in] maps a target to
    [(src, eid)] pairs.  Pair lists are in deterministic fold order. *)
Record PMaps : Type := mkPMaps {
  pm_indeg : NatMap.t nat;
  pm_out   : NatMap.t (list (Id * nat));
  pm_in    : NatMap.t (list (Id * nat));
  pm_nodes : NatMap.t unit
}.

(** Build all four maps in one fold over the edge list.  Every endpoint is
    inserted into [pm_nodes]; [pm_indeg] counts incoming edges (including
    self-loops and parallel edges). *)
Definition build_pmaps (es : list Edge) : PMaps :=
  List.fold_left
    (fun pm e =>
       let indeg := pm.(pm_indeg) in
       let outM := pm.(pm_out) in
       let inM := pm.(pm_in) in
       let nodesM := pm.(pm_nodes) in
       let kd :=
         match NatMap.find e.(dst) indeg with
         | Some k => S k
         | None => 1
         end in
       let indeg' := NatMap.add e.(dst) kd indeg in
       let outs :=
         match NatMap.find e.(src) outM with
         | Some l => l
         | None => []
         end in
       let outM' :=
         NatMap.add e.(src) ((e.(dst), e.(eid)) :: outs) outM in
       let ins :=
         match NatMap.find e.(dst) inM with
         | Some l => l
         | None => []
         end in
       let inM' :=
         NatMap.add e.(dst) ((e.(src), e.(eid)) :: ins) inM in
       let nodesM' :=
         NatMap.add e.(dst) tt (NatMap.add e.(src) tt nodesM) in
       {| pm_indeg := indeg';
          pm_out := outM';
          pm_in := inM';
          pm_nodes := nodesM' |})
    es
    {| pm_indeg := NatMap.empty nat;
       pm_out := NatMap.empty (list (Id * nat));
       pm_in := NatMap.empty (list (Id * nat));
       pm_nodes := NatMap.empty unit |}.

Definition node_count (pm : PMaps) : nat :=
  List.length (NatMap.fold (fun n _ acc => n :: acc) pm.(pm_nodes) []).

(** Initial stack of nodes with residual indegree zero. *)
Definition init_zero_q (pm : PMaps) : list Id :=
  NatMap.fold
    (fun n _ acc =>
       match NatMap.find n pm.(pm_indeg) with
       | Some k => if Nat.eqb k 0 then n :: acc else acc
       | None => n :: acc
       end)
    pm.(pm_nodes) [].

(** Remove one popped node [u]'s outgoing edges from the indegree map,
    decrementing each target and pushing nodes that reach zero onto [q].
    Tail-recursive over the adjacency list. *)
Fixpoint kahn_dec (es : list (Id * nat)) (indeg : NatMap.t nat)
                  (q : list Id) : NatMap.t nat * list Id :=
  match es with
  | [] => (indeg, q)
  | (v, _eid) :: rest =>
      let cur :=
        match NatMap.find v indeg with
        | Some k => k
        | None => 0
        end in
      let nv := match cur with
                | 0 => 0
                | S k' => k'
                end in
      let indeg' := NatMap.add v nv indeg in
      let q' := if Nat.eqb nv 0 then v :: q else q in
      kahn_dec rest indeg' q'
  end.

(** Stack-Kahn loop.  [q] is a LIFO work stack (any zero-indegree node is a
    valid next topo node); [topo_rev] accumulates popped nodes in reverse.
    Fuel bounds the number of pops (one per node at most).  When the queue
    drains the accumulated reverse order is returned; a caller compares its
    length with the node count to distinguish acyclic from cyclic input. *)
Fixpoint kahn_loop (fuel : nat) (indeg : NatMap.t nat)
                   (outM : NatMap.t (list (Id * nat)))
                   (q : list Id) (topo_rev : list Id) : list Id :=
  match q with
  | [] => topo_rev
  | u :: qtail =>
      match fuel with
      | 0 => topo_rev
      | S f =>
          let outs :=
            match NatMap.find u outM with
            | Some l => l
            | None => []
            end in
          let r := kahn_dec outs indeg qtail in
          let indeg1 := fst r in
          let q1 := snd r in
          kahn_loop f indeg1 outM q1 (u :: topo_rev)
      end
  end.

(** Run Kahn and return the topological order in pop order. *)
Definition run_kahn (pm : PMaps) : list Id :=
  let q := init_zero_q pm in
  let n := node_count pm in
  List.rev (kahn_loop (S n) pm.(pm_indeg) pm.(pm_out) q []).

(** Nodes never emitted by Kahn: the residual set that contains every
    cycle (plus downstream reachable nodes). *)
Definition collect_remaining (nodesM : NatMap.t unit)
                             (emittedM : NatMap.t unit) : list Id :=
  NatMap.fold
    (fun n _ acc => if NatMap.mem n emittedM then acc else n :: acc)
    nodesM [].

(** Pick the first residual incoming edge whose source is still in [remainM].
    Scans one adjacency bucket; total scan over a walk is linear in edges. *)
Fixpoint pick_residual_in (remainM : NatMap.t unit)
                         (ins : list (Id * nat)) : option (Id * nat) :=
  match ins with
  | [] => None
  | (s, eid) :: rest =>
      if NatMap.mem s remainM then Some (s, eid)
      else pick_residual_in remainM rest
  end.

(** Tail-recursive prefix take with reversal of the taken segment.
    Returns the taken prefix in the SAME order as [l] via [List.rev]. *)
Fixpoint take_n_rev (n : nat) (l : list nat) (acc : list nat) : list nat :=
  match n, l with
  | 0, _ => acc
  | _, [] => acc
  | S n', x :: xs => take_n_rev n' xs (x :: acc)
  end.

Definition prefix_forward (n : nat) (l : list nat) : list nat :=
  List.rev (take_n_rev n l []).

(** Backward cycle walk.

    The walk traverses incoming edges backwards: at current node [cur = x_i]
    it chooses a residual edge [f_i : x_{i+1} -> x_i] (stored in [pm_in] as
    [(src, eid)] with [src = x_{i+1}], [dst = cur = x_i]).  [pos] maps each
    visited node to its index.  On hitting [x_{i+1} = x_k], the directed
    cycle in certificate walk order is [f_i, f_{i-1}, ..., f_k], which is
    exactly the prefix of [eid :: rev_edges] of length [(S depth) - k].

    Returns the ordered edge-id list (walk order), or [None] if the fuel or
    map invariants are violated (the caller turns that into [PR_Error]). *)
Fixpoint find_cycle_back (fuel : nat) (remainM : NatMap.t unit)
                         (inM : NatMap.t (list (Id * nat)))
                         (cur : Id) (pos : NatMap.t nat)
                         (depth : nat) (rev_edges : list nat)
                         : option (list nat) :=
  match fuel with
  | 0 => None
  | S f =>
      match NatMap.find cur inM with
      | None => None
      | Some ins =>
          match pick_residual_in remainM ins with
          | None => None
          | Some (src, eid) =>
              match NatMap.find src pos with
              | Some k =>
                  let revfull := eid :: rev_edges in
                  let L := lin_sub (S depth) k in
                  Some (prefix_forward L revfull)
              | None =>
                  find_cycle_back f remainM inM src
                    (NatMap.add src (S depth) pos) (S depth)
                    (eid :: rev_edges)
              end
          end
      end
  end.

(** Extract a [CycleCert] step list from the Kahn residual set. *)
Definition extract_cycle_steps (pm : PMaps) (rem : list Id)
                               : option (list nat) :=
  let remainM := node_set_map rem in
  match rem with
  | [] => None
  | start :: _ =>
      find_cycle_back (S (List.length rem)) remainM pm.(pm_in)
                      start (NatMap.add start 0 (NatMap.empty nat)) 0 []
  end.

(** First incident edge per node, recorded as a provenance [Origin].
    Fold order makes the earliest input edge win; every recorded origin is
    therefore a real edge with matching system/kind and an endpoint equal to
    [o_node]. *)
Definition build_origin_map (es : list Edge) : NatMap.t Origin :=
  List.fold_left
    (fun m e =>
       let m1 :=
         if NatMap.mem e.(src) m then m
         else NatMap.add e.(src)
                (mkOrigin e.(src) e.(esys) e.(ekind) e.(eid)) m in
       if NatMap.mem e.(dst) m1 then m1
       else NatMap.add e.(dst)
              (mkOrigin e.(dst) e.(esys) e.(ekind) e.(eid)) m1)
    es (NatMap.empty Origin).

(** Total lookup for an origin map; the [None] branch is unreachable because
    every topo node is an endpoint of some edge and [build_origin_map] adds
    all endpoints.  The fallback is itself checked by [verify_cert]. *)
Definition origin_for_node (om : NatMap.t Origin) (n : Id) : Origin :=
  match NatMap.find n om with
  | Some o => o
  | None => mkOrigin n SysA KindLin 0
  end.

(** Producer result at the Coq boundary.  [PR_Error] carries an ASCII
    diagnostic (Coq string, extracted to char list). *)
Inductive ProduceResult : Type :=
  | PR_Cycle (c : CycleCert)
  | PR_Topo  (c : AcyclicCert)
  | PR_Error (msg : string).

(** The decision procedure: build indexes, Kahn the merged graph, and either
    emit a verified TOPO bundle (with both lineage orders and per-sample
    origins) or a CYCLE witness.  Every candidate is run through
    [verify_cert] before it is handed to the emitter/driver. *)
Definition produce (g : Graph) : ProduceResult :=
  let es := g.(g_edges) in
  let pm := build_pmaps es in
  let t := run_kahn pm in
  let nall := node_count pm in
  if Nat.eqb (List.length t) nall then
    let pmA := build_pmaps (lin_edges g SysA) in
    let pmB := build_pmaps (lin_edges g SysB) in
    let tA := run_kahn pmA in
    let tB := run_kahn pmB in
    let om := build_origin_map es in
    let origins := List.map (origin_for_node om) t in
    let c := mkAcyclicCert t tA tB origins in
    if verify_cert g (CertTopo c) then
      PR_Topo c
    else
      PR_Error "producer internal error: generated TOPO certificate failed the Coq checker"
  else
    let emittedM := node_set_map t in
    let rem := collect_remaining pm.(pm_nodes) emittedM in
    match extract_cycle_steps pm rem with
    | Some steps =>
        let c := mkCycleCert steps in
        if verify_cert g (CertCycle c) then
          PR_Cycle c
        else
          PR_Error "producer internal error: generated CYCLE certificate failed the Coq checker"
    | None =>
        PR_Error "producer internal error: cycle extraction failed on the Kahn residual"
    end.
