import MZObservedH5IntegratedResponseDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem full_observed_H5_from_original_feedback
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (ρ : ℝ) {a b : H} (hab : InGeneratorGraph U a b)
    {q : ℝ → H} {r : ℝ → E}
    (h : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J b) 0 r q)
    (t : ℝ) (ht : 0≤t) :
    U t a = a + primitive (feedbackOrbit U (J (J.toContinuousLinearMap.adjoint b))) t +
      primitive (fun s=>q s+J (r s)) t +
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • primitive r s-r s)) t := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let g := feedbackOrthogonalProjection J b
  have hb : b=j (p b)+g := by
    change b=j (p b)+(b-j (p b))
    abel
  have hB : primitive (feedbackOrbit U b) t=
      primitive (feedbackOrbit U (j (p b))) t+primitive (feedbackOrbit U g) t := by
    have he : feedbackOrbit U b=feedbackOrbit U (j (p b))+feedbackOrbit U g := by
      funext s
      change U (max s 0) b=U (max s 0) (j (p b))+U (max s 0) g
      rw [← map_add,←hb]
    rw [he]
    exact feedback_primitive_add_loc _ _ (feedbackOrbit_continuous U hU.1 _).locallyIntegrable
      (feedbackOrbit_continuous U hU.1 _).locallyIntegrable t
  have hA := feedbackOrbit_integrated_graph_value U hU.1 hc hU.2.2 hU.2.1 hab t ht
  change primitive (feedbackOrbit U b) t=U (max t 0) a-a at hA
  rw [max_eq_left ht,hB] at hA
  rw [original_feedback_integrated_Duhamel_H5 U J hU hc ρ h t ht] at hA
  change primitive (feedbackOrbit U (J (p b))) t+
      (primitive (fun s=>q s+J (r s)) t+
        MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • primitive r s-r s)) t)=U t a-a at hA
  rw [(sub_eq_iff_eq_add.mp hA.symm)]
  abel

set_option maxHeartbeats 1200000 in
theorem full_observed_reconstruction_H5
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ S : ℝ → FeedbackState J →L[ℂ] FeedbackState J,
      (∀ t, ‖S t‖≤1) ∧ (∀ g, Continuous (fun t=>S t g)) ∧ (∀ g,S 0 g=g) ∧
      (∀ t≥0,∀ s≥0,∀ g,S t (S s g)=S (t+s) g) ∧
      ∀ a b : H, a∈Set.range J → InGeneratorGraph U a b →
        let g : FeedbackState J := ⟨feedbackOrthogonalProjection J b,
          feedbackOrthogonalProjection_orthogonal J b⟩
        let q := fun t=>(S t g : H)
        ∃ r : L2, Causal r ∧ ‖r‖≤‖(g:H)‖/Real.sqrt (2*ρ) ∧
          OriginalFeedbackHistory U J ρ (g:H) 0 r q ∧
          ∀ t≥0, U t a =
            a+primitive (feedbackOrbit U (J (J.toContinuousLinearMap.adjoint b))) t +
            primitive (fun s=>q s+J (r s)) t +
              MZRawDyson.forcingU U (fun s=>J ((ρ:ℂ) • primitive r s-r s)) t := by
  obtain ⟨S,hN,hC,h0S,hS,hChosen⟩ :=
    original_feedback_hidden_contraction_semigroup U J hU hc hu h0 ρ hρ
  refine ⟨S,hN,hC,h0S,hS,?_⟩
  intro a b _ hab
  let g : FeedbackState J := ⟨feedbackOrthogonalProjection J b,feedbackOrthogonalProjection_orthogonal J b⟩
  obtain ⟨r,hr,hrn,h⟩ := hChosen g
  exact ⟨r,hr,hrn,h,fun t ht=>full_observed_H5_from_original_feedback U J ⟨hU,h0,hu⟩ hc ρ hab h t ht⟩

#print axioms full_observed_H5_from_original_feedback
#print axioms full_observed_reconstruction_H5
end MZResidue
