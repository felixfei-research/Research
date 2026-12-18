import MZSingleDatumPrimitive

open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem OriginalFeedbackHistoryOn.integrate_graph
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {ρ T : ℝ} {g : H} {F r : ℝ→E} {q : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J ρ T g F r q) (t : ℝ) (ht : t∈Icc 0 T) :
    InGeneratorGraph U (primitive (fun s=>primitive q s+J (primitive r s)) t)
      (primitive q t-t • g+J ((ρ:ℂ) • primitive (primitive r) t-primitive (primitive F) t)) := by
  let j := J.toContinuousLinearMap
  let X := fun s=>primitive q s+j (primitive r s)
  let Y := fun s=>q s-g+j ((ρ:ℂ) • primitive r s-primitive F s)
  have hR := locallyIntegrable_continuous_primitive r h.2.2.1
  have hF := locallyIntegrable_continuous_primitive F h.2.2.2.1
  have hX : Continuous X := (locallyIntegrable_continuous_primitive q h.1.locallyIntegrable).add
    (j.continuous.comp hR)
  have hY : Continuous Y := (h.1.sub continuous_const).add
    (j.continuous.comp ((hR.const_smul (ρ:ℂ)).sub hF))
  have hG (s : ℝ) (hs : s∈Icc 0 t) : InGeneratorGraph U (X s) (Y s) := by
    have he := h.2.2.2.2.2 s ⟨hs.1,hs.2.trans ht.2⟩
    rw [primitive_add_observed J s hs.1 q r h.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
        (locInt_interval _ h.2.2.1 0 s))] at he
    exact he
  have hOut := generatorGraph_primitive_on_horizon U hU hc hu h0 X Y hX hY t ht.1 hG
  have hE : primitive Y t=
      primitive q t-t • g+j ((ρ:ℂ) • primitive (primitive r) t-primitive (primitive F) t) := by
    have hD : Continuous ((ρ:ℂ) • primitive r-primitive F) := by
      change Continuous (fun s => (ρ:ℂ) • primitive r s - primitive F s)
      exact (hR.const_smul (ρ:ℂ)).sub hF
    have hJ : Continuous (fun s=>j (((ρ:ℂ) • primitive r-primitive F) s)) := j.continuous.comp hD
    have hQ : Continuous (q-(fun _=>g)) := h.1.sub continuous_const
    change primitive ((q-(fun _=>g))+(fun s=>j (((ρ:ℂ) • primitive r-primitive F) s))) t=_
    rw [feedback_primitive_add_loc _ _ hQ.locallyIntegrable hJ.locallyIntegrable,
      feedback_primitive_sub_loc _ _ h.1.locallyIntegrable continuous_const.locallyIntegrable,
      feedback_primitive_CLM j _ hD.locallyIntegrable]
    let A : ℝ → E := (ρ:ℂ) • primitive r
    have hA : Continuous A := by
      change Continuous (fun s => (ρ:ℂ) • primitive r s)
      exact hR.const_smul _
    change _ + j (primitive (A-primitive F) t) = _
    rw [feedback_primitive_sub_loc _ _ hA.locallyIntegrable hF.locallyIntegrable]
    dsimp only [A]
    rw [feedback_primitive_const_smul]
    simp [primitive,intervalIntegral.integral_const]
  rw [hE] at hOut
  exact hOut

theorem OriginalFeedbackHistoryOn.primitive_zero_initial
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {ρ T : ℝ} {F r : ℝ→E} {q : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J ρ T 0 F r q) :
    OriginalFeedbackHistoryOn U J ρ T 0 (primitive F) (primitive r) (primitive q) := by
  have hQ := locallyIntegrable_continuous_primitive q h.1.locallyIntegrable
  have hR := locallyIntegrable_continuous_primitive r h.2.2.1
  have hF := locallyIntegrable_continuous_primitive F h.2.2.2.1
  refine ⟨hQ,by simp [primitive],hR.locallyIntegrable,hF.locallyIntegrable,?_ ,?_⟩
  · intro t
    rw [← feedback_primitive_CLM _ _ h.1.locallyIntegrable]
    have he : (fun t=>J.toContinuousLinearMap.adjoint (q t))=0 := funext h.2.2.2.2.1
    rw [he]
    change (∫ _ in (0:ℝ)..t, (0:E))=0
    exact intervalIntegral.integral_zero
  · intro t ht
    simpa only [smul_zero,sub_zero] using h.integrate_graph hU hc hu h0 t ht

theorem finiteFeedbackFamily.primitive_commutes
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (a : Friction) (f : F2 T) :
    horizonPrimitive T (A.R a f)=A.R a (horizonPrimitive T f) := by
  have hv := (A.zero_init a f).primitive_zero_initial hU hc hu h0
  have hp : OriginalFeedbackHistoryOn U J a.1 T 0
      (extendHorizon T (horizonPrimitive T f))
      (extendHorizon T (horizonPrimitive T (A.R a f))) (primitive (A.C a f)) :=
    hv.ae_congr (feedback_lp_locally_integrable _) (feedback_lp_locally_integrable _)
      ((extendHorizon_ae_local T _).trans (horizonPrimitive_ae T _))
      ((extendHorizon_ae_local T _).trans (horizonPrimitive_ae T _))
  exact finiteFeedbackFamily.readout_eq hT hc h0 hp (A.zero_init a (horizonPrimitive T f))

#print axioms finiteFeedbackFamily.primitive_commutes
end MZResidue
