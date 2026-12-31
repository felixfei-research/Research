import EndoOriginalCountBrackets
import EndoRealFriedrichs
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

instance (Ω : Set Plane) : CompleteSpace (endoGlobalHilbertGraph (endoDirichletGraph Ω)) :=
  (endo_global_hilbert_closed (endo_dirichlet_graph_closed Ω)).completeSpace_coe

abbrev endoActualDomain (D : ℝ) (q : ℕ) := assembledDomain D q (printedBlockSignal q)
abbrev EndoActualForm (D : ℝ) (q : ℕ) := endoGlobalHilbertGraph (endoDirichletGraph (endoActualDomain D q))
abbrev EndoActualMass (D : ℝ) (q : ℕ) := endoDomainMassSpace (endoActualDomain D q)
def endoActualJ (D : ℝ) (q : ℕ) : EndoActualForm D q→L[ℝ] EndoActualMass D q :=
  endoDirichletMassMap _ isOpen_interior.measurableSet

def endoActualGrad (D : ℝ) (q : ℕ) : EndoActualForm D q→L[ℝ] PlaneGrad :=
  endoGlobalGradient _

theorem endo_actual_J_norm (D : ℝ) (q : ℕ) (u : EndoActualForm D q) :
    ‖u‖^2=‖endoActualJ D q u‖^2+‖endoActualGrad D q u‖^2 :=
  endo_global_hilbert_norm _ u

theorem endo_actual_J_injective {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) :
    Function.Injective (endoActualJ D q) := by
  intro u v h
  apply endo_global_mass_injective D q (printedBlockSignal q) (B:=endoDirichletGraph (endoActualDomain D q))
    (endo_completed_global_mixed hd hD q hq (printedBlockSignal q))
  exact congrArg Subtype.val h

theorem endo_actual_J_dense (D : ℝ) (q : ℕ) : DenseRange (endoActualJ D q) :=
  endo_dirichlet_mass_dense _ isOpen_interior

theorem endo_actual_J_compact {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) :
    EndoSequentialCompactLinear (endoActualJ D q) := by
  intro x hx
  obtain ⟨m,φ,hφ,hm⟩:=endo_actual_global_compact hd hD q (endo_dirichlet_graph_closed (endoActualDomain D q))
    (endo_completed_global_mixed hd hD q hq (printedBlockSignal q)) x hx
  have hM : m∈endoDomainMassSpace (endoActualDomain D q) := by
    apply (ContinuousLinearMap.isClosed_ker (endoOutsideRestrict (endoActualDomain D q))).mem_of_tendsto hm
    exact Eventually.of_forall (fun n=>(endoActualJ D q (x (φ n))).property)
  refine ⟨⟨m,hM⟩,φ,hφ,?_⟩
  apply tendsto_subtype_rng.mpr
  exact hm

def endoActualLaplaceGraph (D : ℝ) (q : ℕ) (x y : EndoActualMass D q) : Prop :=
  endoGenericOperatorGraph (endoActualJ D q) x y

theorem endo_actual_laplace_form (D : ℝ) (q : ℕ) (x y : EndoActualMass D q) :
    endoActualLaplaceGraph D q x y ↔
      ∃ u : EndoActualForm D q,endoActualJ D q u=x ∧
        ∀ v : EndoActualForm D q,⟪endoActualGrad D q v,endoActualGrad D q u⟫_ℝ=⟪endoActualJ D q v,y⟫_ℝ := by
  apply endo_generic_operator_matches_form
  intro w z
  rfl

theorem endo_actual_laplace_selfadjoint (D : ℝ) (q : ℕ) (x y : EndoActualMass D q) :
    endoActualLaplaceGraph D q x y ↔
      ∀ w v,endoActualLaplaceGraph D q w v→⟪w,y⟫_ℝ=⟪v,x⟫_ℝ :=
  endo_generic_operator_selfadjoint_graph _ _ _

theorem endo_actual_laplace_domain_dense {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ)) :
    Dense {x : EndoActualMass D q | ∃ y,endoActualLaplaceGraph D q x y} := by
  have H := endo_generic_resolvent_dense (endoActualJ D q) (endo_actual_J_injective hd hD q hq) (endo_actual_J_dense D q)
  have h : {x : EndoActualMass D q | ∃ y,endoActualLaplaceGraph D q x y}=range (endoGenericResolvent (endoActualJ D q)) := by
    ext x
    exact endo_generic_operator_domain (endoActualJ D q) x
  rw [h]
  exact H

#print axioms endo_actual_J_injective
#print axioms endo_actual_J_dense
#print axioms endo_actual_J_compact
#print axioms endo_actual_laplace_form
#print axioms endo_actual_laplace_selfadjoint
#print axioms endo_actual_laplace_domain_dense
end EndoConnected
