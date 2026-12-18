import MZFeedbackInitialOrbitDraft

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

def feedbackOrthogonalProjection (J : E →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint

theorem feedbackOrthogonalProjection_orthogonal (J : E →ₗᵢ[ℂ] H) (v : H) :
    J.toContinuousLinearMap.adjoint (feedbackOrthogonalProjection J v)=0 := by
  change J.toContinuousLinearMap.adjoint
    (v-J (J.toContinuousLinearMap.adjoint v))=0
  rw [map_sub,feedback_adjoint_isometry_left,sub_self]

theorem feedbackOrbit_integrated_graph_value
    (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {v w : H} (hvw : InGeneratorGraph U v w)
    (t : ℝ) (ht : 0≤t) :
    primitive (feedbackOrbit U w) t = feedbackOrbit U v t-v := by
  have hx := feedbackOrbit_continuous U hU v
  have hy := feedbackOrbit_continuous U hU w
  have hag (s : ℝ) : InGeneratorGraph U (feedbackOrbit U v s) (feedbackOrbit U w s) :=
    feedback_semigroup_graph_invariant U hu hvw _ (le_max_right _ _)
  have hxI : IntegrableOn (feedbackOrbit U v) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hx.intervalIntegrable 0 t)
  have hyI : IntegrableOn (feedbackOrbit U w) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hy.intervalIntegrable 0 t)
  have hin := generatorGraph_integral U hU hc hu h0 _ _ hxI hyI (Filter.Eventually.of_forall hag)
  have hcomp := feedback_semigroup_primitive_graph U hU hu h0 v t ht
  have hg' : InGeneratorGraph U (primitive (feedbackOrbit U v) t)
      (primitive (feedbackOrbit U w) t) := by
    unfold primitive
    simpa only [intervalIntegral.integral_of_le ht] using hin
  unfold InGeneratorGraph at hg' hcomp
  rw [feedbackOrbit,max_eq_left ht]
  exact UniqueDiffWithinAt.eq_deriv (Ici (0:ℝ)) (uniqueDiffWithinAt_Ici (0:ℝ)) hg' hcomp

set_option maxHeartbeats 1000000 in
theorem actual_ambient_feedback_domain_history
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ)
    {v w : H} (hvw : InGeneratorGraph U v w) :
    let q := fun s => feedbackOrthogonalProjection J (feedbackOrbit U v s)
    let r := fun s => J.toContinuousLinearMap.adjoint (feedbackOrbit U v s)
    let f := fun s => (ρ:ℂ) • r s-J.toContinuousLinearMap.adjoint (feedbackOrbit U w s)
    Continuous q ∧ Continuous r ∧ Continuous f ∧
    q 0 = feedbackOrthogonalProjection J v ∧
    (∀ s,J.toContinuousLinearMap.adjoint (q s)=0) ∧
    (∀ t≥0, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
      (q t-feedbackOrthogonalProjection J v + J ((ρ:ℂ) • primitive r t-primitive f t))) := by
  let p := J.toContinuousLinearMap.adjoint
  let Q := feedbackOrthogonalProjection J
  let x := feedbackOrbit U v
  let y := feedbackOrbit U w
  let q := fun s => Q (x s)
  let r := fun s => p (x s)
  let f := fun s => (ρ:ℂ) • r s-p (y s)
  have hx := feedbackOrbit_continuous U hU v
  have hy := feedbackOrbit_continuous U hU w
  have hqc : Continuous q := Q.continuous.comp hx
  have hrc : Continuous r := p.continuous.comp hx
  have hpc : Continuous (fun s=>p (y s)) := p.continuous.comp hy
  have hfc : Continuous f := (hrc.const_smul (ρ:ℂ)).sub hpc
  refine ⟨hqc,hrc,hfc,?_,fun s=>feedbackOrthogonalProjection_orthogonal J _,?_⟩
  · simp [feedbackOrbit,h0]
  intro t ht
  have hxq : (fun s => q s+J (r s)) = x := by
    funext s
    change x s-J (p (x s))+J (p (x s))=x s
    abel
  have hp (s : ℝ) : primitive (fun x=>p (y x)) s = p (primitive y s) := by
    apply p.intervalIntegral_comp_comm (hy.intervalIntegrable 0 s)
  have hR : primitive f t=(ρ:ℂ) • primitive r t - p (primitive y t) := by
    change (∫ s in (0:ℝ)..t, (ρ:ℂ) • r s-p (y s))=_
    rw [intervalIntegral.integral_sub ((hrc.const_smul (ρ:ℂ)).intervalIntegrable _ _)
      (hpc.intervalIntegrable _ _),intervalIntegral.integral_smul]
    change (ρ:ℂ) • primitive r t - primitive (fun s=>p (y s)) t=_
    rw [hp]
  have hL := feedbackOrbit_integrated_graph_value U hU hc hu h0 hvw t ht
  change primitive y t = x t-v at hL
  have hY : q t-Q v+J ((ρ:ℂ) • primitive r t-primitive f t)=x t-v := by
    rw [hR,hL,sub_sub_cancel,map_sub]
    change (x t-J (p (x t)))-(v-J (p v))+
      J.toContinuousLinearMap (p (x t)-p v)=x t-v
    rw [map_sub]
    change (x t-J (p (x t)))-(v-J (p v))+(J (p (x t))-J (p v))=x t-v
    abel
  change InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
    (q t-Q v+J ((ρ:ℂ) • primitive r t-primitive f t))
  rw [hxq,hY]
  simpa only [x,feedbackOrbit,max_eq_left ht] using feedback_semigroup_primitive_graph U hU hu h0 v t ht

#print axioms actual_ambient_feedback_domain_history
end MZResidue
