(** * Independently checkable certificate verification.

    This module defines the certificate checker as plain executable Coq
    functions and proves its soundness:

    - [check_cycle g c = true] implies that [c] describes a real closed
      directed walk of edges of [g], hence [g] contains a cycle.  A single
      step is a verified alias self-loop; a walk mixing [Lin]/[Alias]
      edges tagged [SysA]/[SysB] is a cross-table cycle.
    - [check_acyclic_cert g c = true] implies a strictly-increasing rank
      map for every edge of the merged graph and of both lineage tables,
      plus a verified origin witness for every delivered sample.  A graph
      whose edges all increase a rank cannot contain a closed walk.

    The same functions are extracted to OCaml and linked into the delivered
    executable, so the runtime [verify] command executes these exact
    definitions.  No axioms or [Admitted] are used.

    NOTE: this source is kept ASCII-only on purpose so that every Coq
    installation in the delivery environment lexes it identically.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Lineage.Model.
Require Import Lineage.Maps.
Require Import Lineage.Util.
Import ListNotations.

(* ===================================================================== *)
(*  Executable checker                                                    *)
(* ===================================================================== *)

(** Resolve certificate edge ids to the corresponding edges, in walk order. *)
Fixpoint resolve_go (em : NatMap.t Edge) (ids : list nat)
                   (acc : list Edge) : option (list Edge) :=
  match ids with
  | [] => Some (List.rev acc)
  | i :: is =>
      match NatMap.find i em with
      | Some e => resolve_go em is (e :: acc)
      | None => None
      end
  end.

Definition resolve_cycle_steps (g : Graph) (ids : list nat) : option (list Edge) :=
  resolve_go (edge_map g) ids [].

(** Adjacency check for consecutive edges of a walk (declared direction).
    The recursive call is on the direct tail [xs], structurally smaller. *)
Fixpoint chain_adj_b (es : list Edge) : bool :=
  match es with
  | [] => true
  | [_] => true
  | e1 :: xs =>
      match xs with
      | [] => true
      | e2 :: _ => Nat.eqb e1.(dst) e2.(src) && chain_adj_b xs
      end
  end.

(** Closing check: last edge target equals first edge source. *)
Definition closes_b (es : list Edge) : bool :=
  match es with
  | [] => false
  | e :: _ => Nat.eqb (List.last es e).(dst) e.(src)
  end.

Definition walk_check_b (es : list Edge) : bool :=
  match es with
  | [] => false
  | _ => chain_adj_b es && closes_b es
  end.

Definition check_cycle (g : Graph) (c : CycleCert) : bool :=
  match resolve_cycle_steps g c.(cy_steps) with
  | Some es => walk_check_b es
  | None => false
  end.

(** Check that [rm] assigns a strictly increasing rank to every edge. *)
Definition check_edges_order (rm : NatMap.t nat) (es : list Edge) : bool :=
  List.forallb
    (fun e =>
      match NatMap.find e.(src) rm, NatMap.find e.(dst) rm with
      | Some rs, Some rd => Nat.ltb rs rd
      | _, _ => false
      end)
    es.

(** A topological-order certificate check for one graph.  The map-equality
    conjunct enforces exact node-set coverage; the order conjunct is the
    one used by the soundness proof. *)
Definition check_topo (g : Graph) (t : list Id) : bool :=
  let rm := build_rank t in
  NatMap.equal (fun _ _ => true) (node_set_map (all_endpoints g))
               (node_set_map t)
  && check_edges_order rm g.(g_edges).

(** Verify one origin witness against the edge map.  Top-level so the
    soundness proof can unfold it. *)
Definition origin_valid_one (em : NatMap.t Edge) (o : Origin) : bool :=
  match NatMap.find o.(o_eid) em with
  | Some e =>
      sys_eqb e.(esys) o.(o_sys)
      && kind_eqb e.(ekind) o.(o_kind)
      && (Nat.eqb e.(src) o.(o_node) || Nat.eqb e.(dst) o.(o_node))
  | None => false
  end.

(** Verify every origin witness against the real edge table and check that
    every topo node is covered by an origin witness.  The origin-node set is
    bound ONCE before the coverage scan: rebuilding it inside the per-node
    predicate would be quadratic at 100k samples.  The [let] is
    definitionally the same expression the soundness proof unfolds. *)
Definition check_origins (g : Graph) (t : list Id) (os : list Origin) : bool :=
  let em := edge_map g in
  let onodes := node_set_map (List.map o_node os) in
  List.forallb (origin_valid_one em) os
  && List.forallb (fun n => NatMap.mem n onodes) t.

Definition check_acyclic_cert (g : Graph) (c : AcyclicCert) : bool :=
  check_topo g c.(ac_topo)
  && check_topo (lin_graph g SysA) c.(ac_topoA)
  && check_topo (lin_graph g SysB) c.(ac_topoB)
  && check_origins g c.(ac_topo) c.(ac_origin).

(** The unified certificate verifier executed by the [verify] command. *)
Definition verify_cert (g : Graph) (cert : Cert) : bool :=
  match cert with
  | CertCycle c => check_cycle g c
  | CertTopo c => check_acyclic_cert g c
  end.

(** Rank lookup with a fixed default for nodes absent from the map.  The
    checker only accepts orders whose node set covers every endpoint, so
    the default is never used on a real edge in the soundness proof. *)
Definition rank_of (rm : NatMap.t nat) (x : Id) : nat :=
  match NatMap.find x rm with
  | Some k => k
  | None => 0
  end.

(** A non-empty cons list is not nil; explicit proof term helper. *)
Lemma cons_ne_nil_edge (e : Edge) (l : list Edge) : e :: l <> [].
Proof.
  intro H; inversion H.
Qed.

(* ===================================================================== *)
(*  Specification-level predicates                                       *)
(* ===================================================================== *)

(** A concrete closed directed walk of real edges.  [chain_adj_prop] ties
    consecutive edges; [closes_prop] ties the last back to the first. *)
Fixpoint chain_adj_prop (es : list Edge) : Prop :=
  match es with
  | [] => True
  | [_] => True
  | e1 :: xs =>
      match xs with
      | [] => True
      | e2 :: _ => e1.(dst) = e2.(src) /\ chain_adj_prop xs
      end
  end.

Definition closes_prop (es : list Edge) : Prop :=
  match es with
  | [] => False
  | e :: _ => (List.last es e).(dst) = e.(src)
  end.

Definition ClosedWalkProp (g : Graph) (es : list Edge) : Prop :=
  es <> []
  /\ (forall e, In e es -> In e g.(g_edges))
  /\ chain_adj_prop es
  /\ closes_prop es.

Definition GraphHasCycle (g : Graph) : Prop :=
  exists es, ClosedWalkProp g es.

(** Every edge has both endpoints in [rm] with a strictly larger rank at
    the destination.  This is the semantic content of a checked topo order;
    any such rank map refutes closed walks. *)
Definition RankOrderValid (g : Graph) (rm : NatMap.t nat) : Prop :=
  forall e, In e g.(g_edges) ->
    exists rs rd, NatMap.find e.(src) rm = Some rs
                  /\ NatMap.find e.(dst) rm = Some rd
                  /\ rs < rd.

(** Traceability of every delivered sample to a provenanced original
    record. *)
Definition Traceable (g : Graph) (c : AcyclicCert) : Prop :=
  (forall o, In o c.(ac_origin) ->
     exists e, In e g.(g_edges)
       /\ e.(eid) = o.(o_eid)
       /\ e.(esys) = o.(o_sys)
       /\ e.(ekind) = o.(o_kind)
       /\ (o.(o_node) = e.(src) \/ o.(o_node) = e.(dst)))
  /\ (forall n, In n c.(ac_topo) ->
     exists o, In o c.(ac_origin) /\ o.(o_node) = n).

(** The full success claim delivered by an accepted TOPO certificate. *)
Definition DeliveryOK (g : Graph) (c : AcyclicCert) : Prop :=
  RankOrderValid g (build_rank c.(ac_topo))
  /\ RankOrderValid (lin_graph g SysA) (build_rank c.(ac_topoA))
  /\ RankOrderValid (lin_graph g SysB) (build_rank c.(ac_topoB))
  /\ Traceable g c
  /\ ~ GraphHasCycle g
  /\ ~ GraphHasCycle (lin_graph g SysA)
  /\ ~ GraphHasCycle (lin_graph g SysB).

(* ===================================================================== *)
(*  Reflection lemmas for the boolean checks                             *)
(* ===================================================================== *)

Lemma sys_eqb_true_iff s1 s2 : sys_eqb s1 s2 = true <-> s1 = s2.
Proof. destruct s1, s2; simpl; intuition congruence. Qed.

Lemma kind_eqb_true_iff k1 k2 : kind_eqb k1 k2 = true <-> k1 = k2.
Proof. destruct k1, k2; simpl; intuition congruence. Qed.

Lemma chain_adj_b_true : forall es, chain_adj_b es = true <-> chain_adj_prop es.
Proof.
  intro es.
  induction es as [|e1 xs IH].
  - simpl.
    split.
    + intro; exact I.
    + intro; reflexivity.
  - destruct xs as [|e2 rest].
    + simpl.
      split.
      * intro; exact I.
      * intro; reflexivity.
    + simpl.
      rewrite !Bool.andb_true_iff, Nat.eqb_eq, IH.
      tauto.
Qed.

Lemma closes_b_true : forall es, closes_b es = true <-> closes_prop es.
Proof.
  intro es; destruct es as [|e es'].
  - simpl; split.
    + intro H; discriminate H.
    + intro H; contradiction.
  - simpl; rewrite Nat.eqb_eq; reflexivity.
Qed.

(** Combined reflection for the whole walk check: an accepted walk is
    non-empty, chain-adjacent and closed. *)
Lemma walk_check_b_true : forall es,
  walk_check_b es = true ->
  es <> [] /\ chain_adj_prop es /\ closes_prop es.
Proof.
  intros es H.
  destruct es as [|e0 es'].
  - simpl in H; discriminate H.
  - unfold walk_check_b in H.
    simpl in H.
    assert (Hboth : chain_adj_b (e0 :: es') = true
                    /\ closes_b (e0 :: es') = true)
      by exact (proj1 (Bool.andb_true_iff _ _) H).
    destruct Hboth as [Hc Hcl].
    assert (Hcp : chain_adj_prop (e0 :: es'))
      by exact (proj1 (chain_adj_b_true (e0 :: es')) Hc).
    assert (Hlp : closes_prop (e0 :: es'))
      by exact (proj1 (closes_b_true (e0 :: es')) Hcl).
    exact (conj (cons_ne_nil_edge e0 es') (conj Hcp Hlp)).
Qed.

(* ===================================================================== *)
(*  FMap bridge lemmas                                                   *)
(* ===================================================================== *)

(** Every value found in a fold-built edge map is one of the folded edges
    and its key is its id. *)
Lemma fold_edge_find_inv :
  forall (l : list Edge) (m0 : NatMap.t Edge) (i : nat) (e : Edge),
    NatMap.find i (List.fold_left (fun m e => NatMap.add e.(eid) e m) l m0) = Some e ->
    (In e l /\ e.(eid) = i) \/ NatMap.find i m0 = Some e.
Proof.
  induction l as [|x xs IH]; intros m0 i e H.
  - right; exact H.
  - simpl in H.
    specialize (IH (NatMap.add x.(eid) x m0) i e H).
    destruct IH as [[Hin Heq]|Hm].
    + left; split; [apply in_cons; exact Hin|exact Heq].
    + destruct (Nat.eq_dec x.(eid) i) as [Eq|Neq].
      * rewrite (@NatMapF.add_eq_o Edge m0 x.(eid) i x Eq) in Hm.
        injection Hm as He; subst e.
        left; split; [left; reflexivity|exact Eq].
      * rewrite (@NatMapF.add_neq_o Edge m0 x.(eid) i x Neq) in Hm.
        right; exact Hm.
Qed.

Lemma edge_map_find_sound (g : Graph) (i : nat) (e : Edge) :
  NatMap.find i (edge_map g) = Some e ->
  In e g.(g_edges) /\ e.(eid) = i.
Proof.
  unfold edge_map; intro H.
  pose proof (fold_edge_find_inv g.(g_edges) (NatMap.empty Edge) i e H) as Hk.
  destruct Hk as [[Hin Heq]|Hm].
  - exact (conj Hin Heq).
  - rewrite (@NatMapF.empty_o Edge i) in Hm; discriminate.
Qed.

(** Membership in [a :: l] as a disjunction. *)
Lemma in_cons_iff' (x a : Id) (l : list Id) :
  In x (a :: l) <-> a = x \/ In x l.
Proof.
  split.
  - intros H; exact (List.in_inv H).
  - intros [H|H].
    + rewrite H; apply List.in_eq.
    + apply List.in_cons; exact H.
Qed.

(** Membership in a node-set map built by folding [add] is membership in
    the initial map or in the list. *)
Lemma node_set_fold_in :
  forall (l : list Id) (m0 : NatMap.t unit) (q : Id),
    NatMap.In q
        (List.fold_left (fun m y => NatMap.add y tt m) l m0)
    <-> NatMap.In q m0 \/ In q l.
Proof.
  intros l; induction l as [|a l IH]; intros m0 q.
  - simpl.
    split.
    + intro H; left; exact H.
    + intros [H|H]; [exact H|inversion H].
  - simpl List.fold_left.
    rewrite IH, (@NatMapF.add_in_iff unit m0 a q tt),
            (in_cons_iff' q a l).
    tauto.
Qed.

Lemma node_set_map_in (l : list Id) (x : Id) :
  NatMap.In x (node_set_map l) <-> In x l.
Proof.
  unfold node_set_map.
  rewrite node_set_fold_in, (@NatMapF.empty_in_iff unit x).
  split.
  - intros [H|H]; [destruct H|exact H].
  - intros H; right; exact H.
Qed.

(* ===================================================================== *)
(*  Cycle certificate soundness                                          *)
(* ===================================================================== *)

Lemma resolve_go_real :
  forall (g : Graph) (ids : list nat) (acc : list Edge) (es : list Edge),
    resolve_go (edge_map g) ids acc = Some es ->
    (forall e, In e (List.rev acc) -> In e g.(g_edges)) ->
    forall e, In e es -> In e g.(g_edges).
Proof.
  intros g ids; induction ids as [|i is IH]; intros acc es H Hacc.
  - simpl in H.
    injection H as Heq.
    rewrite <- Heq.
    exact Hacc.
  - simpl resolve_go in H.
    destruct (NatMap.find i (edge_map g)) as [e0|] eqn:F; [|discriminate H].
    assert (Hacc' : forall e, In e (List.rev (e0 :: acc)) -> In e g.(g_edges)).
    { intros e He.
      simpl in He.
      rewrite in_app_iff in He.
      destruct He as [He|He].
      + exact (Hacc e He).
      + destruct (List.in_inv He) as [Eq|Hnil]; [subst e|inversion Hnil].
        exact (proj1 (edge_map_find_sound g i e0 F)). }
    exact (IH (e0 :: acc) es H Hacc').
Qed.

Theorem check_cycle_sound (g : Graph) (c : CycleCert) :
  check_cycle g c = true ->
  exists es, resolve_cycle_steps g c.(cy_steps) = Some es
             /\ ClosedWalkProp g es.
Proof.
  unfold check_cycle.
  destruct (resolve_cycle_steps g c.(cy_steps)) as [es|] eqn:R;
    [intro H|intro H; discriminate H].
  unfold resolve_cycle_steps in R.
  pose proof (walk_check_b_true es H) as HWb.
  destruct HWb as [Hne [Hc Hcl]].
  assert (Hacc0 : forall e, In e (List.rev []) -> In e g.(g_edges)).
  { intros e He; inversion He. }
  assert (Hreal : forall e, In e es -> In e g.(g_edges)) by
    exact (resolve_go_real g c.(cy_steps) [] es R Hacc0).
  exists es.
  split.
  - reflexivity.
  - exact (conj Hne (conj Hreal (conj Hc Hcl))).
Qed.

Theorem check_cycle_has_cycle (g : Graph) (c : CycleCert) :
  check_cycle g c = true -> GraphHasCycle g.
Proof.
  intro H; destruct (check_cycle_sound g c H) as [es [_ HW]]; exists es; exact HW.
Qed.

(** A concrete self-loop edge is itself a length-1 cycle.  This is the
    formal backing for the mandatory alias-self-loop test shape
    [X A u u]. *)
Lemma self_loop_is_cycle (g : Graph) (e : Edge) :
  In e g.(g_edges) -> e.(src) = e.(dst) -> GraphHasCycle g.
Proof.
  intros Hin Hloop.
  exists [e].
  unfold ClosedWalkProp.
  split.
  - exact (cons_ne_nil_edge e []).
  - split.
    + intros x Hx.
      destruct (List.in_inv Hx) as [Eq|Hnil].
      * subst x; exact Hin.
      * inversion Hnil.
    + split.
      * exact I.
      * unfold closes_prop; simpl; exact (eq_sym Hloop).
Qed.

(* ===================================================================== *)
(*  Topological/rank certificate soundness                               *)
(* ===================================================================== *)

Lemma check_edges_order_sound (rm : NatMap.t nat) (es : list Edge) :
  check_edges_order rm es = true ->
  forall e, In e es ->
    exists rs rd, NatMap.find e.(src) rm = Some rs
                  /\ NatMap.find e.(dst) rm = Some rd
                  /\ rs < rd.
Proof.
  unfold check_edges_order.
  rewrite List.forallb_forall.
  intros H e He.
  specialize (H e He).
  simpl in H.
  destruct (NatMap.find e.(src) rm) as [rs|] eqn:Fs.
  - destruct (NatMap.find e.(dst) rm) as [rd|] eqn:Fd.
    + simpl in H.
      rewrite Nat.ltb_lt in H.
      exists rs, rd.
      exact (conj eq_refl (conj eq_refl H)).
    + simpl in H; discriminate H.
  - simpl in H; discriminate H.
Qed.

Theorem check_topo_sound (g : Graph) (t : list Id) :
  check_topo g t = true -> RankOrderValid g (build_rank t).
Proof.
  unfold check_topo.
  intros H.
  rewrite Bool.andb_true_iff in H.
  destruct H as [_ Hord].
  exact (check_edges_order_sound (build_rank t) g.(g_edges) Hord).
Qed.

(** A rank function strictly increasing along every edge refutes any
    closed directed walk. *)
Lemma last_default_indep : forall (l : list Edge) (d1 d2 : Edge),
  l <> [] -> List.last l d1 = List.last l d2.
Proof.
  intros l.
  induction l as [|e l IH].
  - intros d1 d2 Hne; exfalso; exact (Hne eq_refl).
  - intros d1 d2 _.
    destruct l as [|e' l'].
    + reflexivity.
    + change (List.last (e' :: l') d1 = List.last (e' :: l') d2).
      exact (IH d1 d2 (cons_ne_nil_edge e' l')).
Qed.

(** Characterization of the consecutive-edge condition for a list with at
    least two edges, stated as a rewrite-friendly equivalence. *)
Lemma chain_adj_prop_cons2 (e1 e2 : Edge) (rest : list Edge) :
  chain_adj_prop (e1 :: e2 :: rest)
  <-> e1.(dst) = e2.(src) /\ chain_adj_prop (e2 :: rest).
Proof.
  unfold chain_adj_prop.
  simpl.
  tauto.
Qed.

Lemma adj_chain_rank :
  forall (es : list Edge) (r : Id -> nat),
    chain_adj_prop es ->
    (forall e, In e es -> r e.(src) < r e.(dst)) ->
    es <> [] ->
    forall (d : Edge), r (List.hd d es).(src) < r (List.last es d).(dst).
Proof.
  intros es r.
  induction es as [|e1 xs IH].
  - intros Hc Hor Hne d.
    exfalso; exact (Hne eq_refl).
  - intros Hc Hor Hne d.
    destruct xs as [|e2 rest].
    + change (r e1.(src) < r e1.(dst)).
      exact (Hor e1 (@List.in_eq Edge e1 [])).
    + rewrite chain_adj_prop_cons2 in Hc.
      destruct Hc as [Hadj Hc'].
      assert (Htail : forall e, In e (e2 :: rest) -> r e.(src) < r e.(dst)).
      { intros e He.
        exact (Hor e (@List.in_cons Edge e1 e (e2 :: rest) He)). }
      assert (IH2 := IH Hc' Htail (cons_ne_nil_edge e2 rest) e2).
      change (r e1.(src) < r (List.last (e2 :: rest) d).(dst)).
      rewrite (last_default_indep (e2 :: rest) d e2
                 (cons_ne_nil_edge e2 rest)).
      assert (H1 : r e1.(src) < r e1.(dst)).
      { exact (Hor e1 (@List.in_eq Edge e1 (e2 :: rest))). }
      rewrite Hadj in H1.
      exact (Nat.lt_trans (r e1.(src)) (r e2.(src))
               (r (List.last (e2 :: rest) e2).(dst)) H1 IH2).
Qed.

(** A chain whose rank strictly increases along every edge cannot close:
    the closing equality identifies the last destination with the first
    source, yielding [n < n]. *)
Lemma walk_rank_contradiction (r : Id -> nat) (e0 : Edge) (es' : list Edge)
  (Hchain : chain_adj_prop (e0 :: es'))
  (Hord : forall e, In e (e0 :: es') -> r e.(src) < r e.(dst))
  (Hclose : closes_prop (e0 :: es')) : False.
Proof.
  assert (Hpath := adj_chain_rank (e0 :: es') r Hchain Hord
                    (cons_ne_nil_edge e0 es') e0).
  change (r e0.(src) < r (List.last (e0 :: es') e0).(dst)) in Hpath.
  assert (Heq : (List.last (e0 :: es') e0).(dst) = e0.(src)) by exact Hclose.
  rewrite Heq in Hpath.
  exact (Nat.lt_irrefl (r e0.(src)) Hpath).
Qed.

Lemma rank_order_refutes_walk (g : Graph) (rm : NatMap.t nat) :
  RankOrderValid g rm -> forall es, ClosedWalkProp g es -> False.
Proof.
  intros HR es HW.
  destruct HW as [Hne [Hmem [Hchain Hclose]]].
  assert (Hr : forall e, In e g.(g_edges) ->
            rank_of rm e.(src) < rank_of rm e.(dst)).
  { intros e He.
    destruct (HR e He) as [rs [rd [Hs [Hd Hlt]]]].
    unfold rank_of.
    rewrite Hs, Hd.
    exact Hlt. }
  assert (Hord : forall e, In e es -> rank_of rm e.(src) < rank_of rm e.(dst)) by
    exact (fun e He => Hr e (Hmem e He)).
  destruct es as [|e0 es'].
  - exact (Hne eq_refl).
  - exact (walk_rank_contradiction (rank_of rm) e0 es' Hchain Hord Hclose).
Qed.

Theorem check_topo_no_cycle (g : Graph) (t : list Id) :
  check_topo g t = true -> ~ GraphHasCycle g.
Proof.
  intros H [es HW].
  exact (rank_order_refutes_walk g (build_rank t) (check_topo_sound g t H) es HW).
Qed.

(* ===================================================================== *)
(*  Acyclic certificate and traceability soundness                       *)
(* ===================================================================== *)

Lemma check_origins_sound (g : Graph) (t : list Id) (os : list Origin) :
  check_origins g t os = true -> Traceable g (mkAcyclicCert t [] [] os).
Proof.
  unfold check_origins.
  intros H.
  simpl in H.
  rewrite Bool.andb_true_iff in H.
  destruct H as [Hall Hcov].
  rewrite List.forallb_forall in Hall, Hcov.
  unfold Traceable.
  split.
  - intros o Ho.
    specialize (Hall o Ho).
    unfold origin_valid_one in Hall.
    destruct (NatMap.find o.(o_eid) (edge_map g)) as [e|] eqn:F;
      [| simpl in Hall; discriminate Hall].
    pose proof (edge_map_find_sound g o.(o_eid) e F) as Hsound.
    destruct Hsound as [Hin Heid].
    simpl in Hall.
    rewrite !Bool.andb_true_iff in Hall.
    destruct Hall as [[Hs Hk] Hn].
    rewrite sys_eqb_true_iff in Hs.
    rewrite kind_eqb_true_iff in Hk.
    rewrite Bool.orb_true_iff in Hn.
    destruct Hn as [Hn|Hn].
    + rewrite Nat.eqb_eq in Hn.
      exists e.
      exact (conj Hin (conj Heid (conj Hs
                (conj Hk (or_introl (eq_sym Hn)))))).
    + rewrite Nat.eqb_eq in Hn.
      exists e.
      exact (conj Hin (conj Heid (conj Hs
                (conj Hk (or_intror (eq_sym Hn)))))).
  - intros n Hn.
    specialize (Hcov n Hn).
    assert (HinM : NatMap.In n (node_set_map (List.map o_node os)))
      by exact (proj2 (@NatMapF.mem_in_iff unit
                         (node_set_map (List.map o_node os)) n) Hcov).
    rewrite node_set_map_in, in_map_iff in HinM.
    destruct HinM as [o [Heq Hmem]].
    exists o.
    exact (conj Hmem Heq).
Qed.

Theorem check_acyclic_cert_sound (g : Graph) (c : AcyclicCert) :
  check_acyclic_cert g c = true -> DeliveryOK g c.
Proof.
  unfold check_acyclic_cert.
  intros H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[Hm HA] HB] HO].
  assert (TVm := check_topo_sound g c.(ac_topo) Hm).
  assert (TVA := check_topo_sound (lin_graph g SysA) c.(ac_topoA) HA).
  assert (TVB := check_topo_sound (lin_graph g SysB) c.(ac_topoB) HB).
  assert (TR := check_origins_sound g c.(ac_topo) c.(ac_origin) HO).
  assert (NM := check_topo_no_cycle g c.(ac_topo) Hm).
  assert (NA := check_topo_no_cycle (lin_graph g SysA) c.(ac_topoA) HA).
  assert (NB := check_topo_no_cycle (lin_graph g SysB) c.(ac_topoB) HB).
  unfold DeliveryOK.
  exact (conj TVm (conj TVA (conj TVB
           (conj TR (conj NM (conj NA NB)))))).
Qed.

(** Main certificate-verification soundness theorem: every certificate
    accepted by the executable checker proves the corresponding claim. *)
Theorem verify_cert_sound (g : Graph) (cert : Cert) :
  verify_cert g cert = true ->
  match cert with
  | CertCycle c => GraphHasCycle g
  | CertTopo c => DeliveryOK g c
  end.
Proof.
  destruct cert as [c|c].
  - exact (check_cycle_has_cycle g c).
  - exact (check_acyclic_cert_sound g c).
Qed.
