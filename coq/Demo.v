(** * Acceptance demonstrations and trusted-core audit.

    Compile with:
      coqc -q -R coq Lineage coq/Demo.v

    It (a) runs [verify_cert] by [vm_compute] on the mandatory shapes
    (alias self-loop, cross-system/kinds closed walk, small TOPO bundle)
    and on tampered witnesses (must be rejected);
    (b) runs the full producer [produce] under [vm_compute] on the same
    graphs and re-checks the produced certificate;
    (c) checks the three soundness theorems and prints their assumptions;
    the expected output is "Closed under the global context" for each,
    i.e. no axioms, no [Admitted], no unresolved parameters.

    ASCII-only source.
*)
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Lineage.Model.
Require Import Lineage.Check.
Require Import Lineage.Produce.
Import ListNotations.

(** Mandatory shape 1: alias self-loop [X A 7 7], edge id 0. *)
Definition demo_self_graph : Graph :=
  mkGraph [mkEdge 0 7 7 SysA KindAlias].

Definition demo_self_cert : Cert := CertCycle (mkCycleCert [0]).

Goal verify_cert demo_self_graph demo_self_cert = true.
Proof. vm_compute; reflexivity. Qed.

(** A tampered self-loop step (edge id 9 absent) must be rejected. *)
Goal verify_cert demo_self_graph (CertCycle (mkCycleCert [9])) = false.
Proof. vm_compute; reflexivity. Qed.

(** Mandatory shape 2: cross-table closed walk with both systems and both
    kinds, in walk order eid 0..3:
      L A 0->1 ; X A 1->2 ; L B 2->3 ; X B 3->0. *)
Definition demo_cross_graph : Graph :=
  mkGraph [ mkEdge 0 0 1 SysA KindLin
          ; mkEdge 1 1 2 SysA KindAlias
          ; mkEdge 2 2 3 SysB KindLin
          ; mkEdge 3 3 0 SysB KindAlias ].

Definition demo_cross_cert : Cert := CertCycle (mkCycleCert [0; 1; 2; 3]).

Goal verify_cert demo_cross_graph demo_cross_cert = true.
Proof. vm_compute; reflexivity. Qed.

(** Tampered cross walk: swapping the last edge breaks adjacency. *)
Goal verify_cert demo_cross_graph (CertCycle (mkCycleCert [0; 1; 2; 0])) = false.
Proof. vm_compute; reflexivity. Qed.

(** A missing edge id is rejected. *)
Goal verify_cert demo_cross_graph (CertCycle (mkCycleCert [0; 1; 2; 4])) = false.
Proof. vm_compute; reflexivity. Qed.

(** Small acyclic chain crossing systems and alias bridges:
      e0 L A 0->1, e1 L A 1->2, e2 X A 2->3,
      e3 L B 3->4, e4 L B 4->5, e5 X B 5->6.
    Merged topo [0..6]; lineage A topo [0;1;2]; lineage B topo [3;4;5];
    one origin per node referencing the earliest incident real edge. *)
Definition demo_ok_graph : Graph :=
  mkGraph [ mkEdge 0 0 1 SysA KindLin
          ; mkEdge 1 1 2 SysA KindLin
          ; mkEdge 2 2 3 SysA KindAlias
          ; mkEdge 3 3 4 SysB KindLin
          ; mkEdge 4 4 5 SysB KindLin
          ; mkEdge 5 5 6 SysB KindAlias ].

Definition demo_ok_cert : Cert :=
  CertTopo (mkAcyclicCert
    [0; 1; 2; 3; 4; 5; 6]
    [0; 1; 2]
    [3; 4; 5]
    [ mkOrigin 0 SysA KindLin 0
    ; mkOrigin 1 SysA KindLin 0
    ; mkOrigin 2 SysA KindLin 1
    ; mkOrigin 3 SysA KindAlias 2
    ; mkOrigin 4 SysB KindLin 3
    ; mkOrigin 5 SysB KindLin 4
    ; mkOrigin 6 SysB KindAlias 5 ]).

Goal verify_cert demo_ok_graph demo_ok_cert = true.
Proof. vm_compute; reflexivity. Qed.

(** A TOPO certificate with a rank violation (order [0;2;1;3;4;5;6]) is
    rejected even though the node set is complete. *)
Definition demo_bad_topo_cert : Cert :=
  CertTopo (mkAcyclicCert
    [0; 2; 1; 3; 4; 5; 6]
    [0; 1; 2]
    [3; 4; 5]
    [ mkOrigin 0 SysA KindLin 0
    ; mkOrigin 1 SysA KindLin 0
    ; mkOrigin 2 SysA KindLin 1
    ; mkOrigin 3 SysA KindAlias 2
    ; mkOrigin 4 SysB KindLin 3
    ; mkOrigin 5 SysB KindLin 4
    ; mkOrigin 6 SysB KindAlias 5 ]).

Goal verify_cert demo_ok_graph demo_bad_topo_cert = false.
Proof. vm_compute; reflexivity. Qed.

(** The producer itself, evaluated in the Coq VM on the self-loop graph,
    must return a CYCLE certificate that the checker accepts. *)
Goal (match produce demo_self_graph with
      | PR_Cycle c => verify_cert demo_self_graph (CertCycle c)
      | PR_Topo _ => false
      | PR_Error _ => false
      end) = true.
Proof. vm_compute; reflexivity. Qed.

(** The producer on the cross-table graph must return an accepted cycle. *)
Goal (match produce demo_cross_graph with
      | PR_Cycle c => verify_cert demo_cross_graph (CertCycle c)
      | PR_Topo _ => false
      | PR_Error _ => false
      end) = true.
Proof. vm_compute; reflexivity. Qed.

(** The producer on the acyclic chain must return an accepted TOPO bundle. *)
Goal (match produce demo_ok_graph with
      | PR_Topo c => verify_cert demo_ok_graph (CertTopo c)
      | PR_Cycle _ => false
      | PR_Error _ => false
      end) = true.
Proof. vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(*  Trusted-core audit                                                    *)
(* ===================================================================== *)

Check Lineage.Check.verify_cert_sound.
Check Lineage.Check.check_cycle_has_cycle.
Check Lineage.Check.check_acyclic_cert_sound.

Print Assumptions Lineage.Check.verify_cert_sound.
Print Assumptions Lineage.Check.check_cycle_has_cycle.
Print Assumptions Lineage.Check.check_acyclic_cert_sound.
