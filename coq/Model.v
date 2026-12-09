(** * Core domain model for two-system sample lineage merging.

    We model the merged dataset as a **directed labeled multigraph**:

    - Each input record is an [Edge] with a unique [eid] (its 0-based ordinal
      among the [L]/[X] lines of the input file).
    - [ekind = KindLin] is a lineage edge contributed by one of the two
      sample lineage systems; its direction is parent/ancestor -> child.
    - [ekind = KindAlias] is a sample-alias declaration contributed by one
      system.  Alias records are first-class directed edges of the merged
      graph: an alias [X A u u] is therefore a length-1 self-loop, and a
      closed walk mixing [Lin]/[Alias] edges from [SysA]/[SysB] is a
      cross-table cycle.
    - [esys] preserves the provenance ("which of the two systems reported
      this edge"), which every cycle certificate carries.

    The two lineage tables themselves are the subgraphs filtered by
    ([KindLin], [SysA]) and ([KindLin], [SysB]); the certificate bundle
    contains independent topological orders for both, so the premise
    "each lineage is acyclic" is itself machine-checked.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.Ascii.
Require Import Coq.Strings.String.
Require Import Lineage.Util.
Import ListNotations.

Definition Id := Util.Id.

(** The two source systems whose lineage tables are merged. *)
Inductive Sys : Type := SysA | SysB.

(** Edge kind: ordinary lineage relation or sample alias. *)
Inductive Kind : Type := KindLin | KindAlias.

Definition sys_eqb (s1 s2 : Sys) : bool :=
  match s1, s2 with
  | SysA, SysA => true
  | SysB, SysB => true
  | _, _ => false
  end.

Definition kind_eqb (k1 k2 : Kind) : bool :=
  match k1, k2 with
  | KindLin, KindLin => true
  | KindAlias, KindAlias => true
  | _, _ => false
  end.

Definition sys_to_chars (s : Sys) : list ascii :=
  match s with SysA => [Ascii.ascii_of_nat 65] (* 'A' *)
             | SysB => [Ascii.ascii_of_nat 66] (* 'B' *) end.

Definition kind_to_chars (k : Kind) : list ascii :=
  match k with
  | KindLin => str_to_chars "L"
  | KindAlias => str_to_chars "X"
  end.

(** One labeled, provenanced directed edge. *)
Record Edge : Type := mkEdge {
  eid  : nat;
  src  : Id;
  dst  : Id;
  esys : Sys;
  ekind : Kind
}.

(** A merged graph is just its edge list; [eid] values are unique and are
    the positions in this list (the parser enforces both). *)
Record Graph : Type := mkGraph { g_edges : list Edge }.

Definition empty_graph : Graph := mkGraph [].

(** Lineage-only subgraph of one system (the originally acyclic table). *)
Definition lin_edges (g : Graph) (s : Sys) : list Edge :=
  filter (fun e => kind_eqb e.(ekind) KindLin && sys_eqb e.(esys) s)
         g.(g_edges).

Definition lin_graph (g : Graph) (s : Sys) : Graph :=
  mkGraph (lin_edges g s).

(** All endpoint ids (with duplicates) of a graph. *)
Definition all_endpoints (g : Graph) : list Id :=
  flat_map (fun e => [e.(src); e.(dst)]) g.(g_edges).

(** Sorted list of distinct node ids. *)
Definition node_set_sorted (g : Graph) : list Id :=
  dedup_adj_sorted (nat_sort (all_endpoints g)).

(** Position (0-based) of [x] in a list, or [None] if absent.  Returns the
    first occurrence; this is the specification-level rank used by the
    soundness theorem. *)
Fixpoint position_in (t : list Id) (x : Id) : option nat :=
  match t with
  | [] => None
  | y :: ys =>
      if Nat.eqb x y then Some 0
      else match position_in ys x with
           | Some k => Some (S k)
           | None => None
           end
  end.

(** A cycle certificate: the ordered list of edge ids forming a closed
    directed walk.  A single id [i] is valid iff edge [i] is a self-loop. *)
Record CycleCert : Type := mkCycleCert { cy_steps : list nat }.

(** One traceability witness: output sample [o_node] is an endpoint of the
    real input edge [o_eid] carrying system/kind provenance. *)
Record Origin : Type := mkOrigin {
  o_node  : Id;
  o_sys   : Sys;
  o_kind  : Kind;
  o_eid   : nat
}.

(** Acyclic-merge certificate: topological orders for the merged graph and
    for each original lineage table, plus one origin witness per output
    sample. *)
Record AcyclicCert : Type := mkAcyclicCert {
  ac_topo  : list Id;
  ac_topoA : list Id;
  ac_topoB : list Id;
  ac_origin : list Origin
}.

Inductive Cert : Type :=
  | CertCycle (c : CycleCert)
  | CertTopo (c : AcyclicCert).

(** Producer decision (before or after runtime re-checking). *)
Inductive Decision : Type :=
  | D_Cycle (c : CycleCert)
  | D_Ok (c : AcyclicCert).

(** Result of one CLI invocation at the Coq boundary.

    - [LynFile]: print [out], and the OCaml driver writes [text] to the
      path selected by [kind] ("topo" -> *.cert, "cycle" -> *.cycle).
    - [LynPlain]: only print [out].
    [code] is the process exit code requested by the Coq logic. *)
Inductive LynCli : Type :=
  | LynFile  (code : nat) (out : string) (kind : string) (text : string)
  | LynPlain (code : nat) (out : string).
