import MZBernsteinDuhamelDraft

open Set MeasureTheory
open scoped Interval Topology

namespace MZResidue.FiniteAuxiliary
set_option maxHeartbeats 1100000

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

noncomputable def feedbackGenerator (D : V →L[ℝ] V) (A : W →L[ℝ] W)
    (P : V →L[ℝ] W) (Q : W →L[ℝ] V) : (V × W) →L[ℝ] (V × W) :=
  ((D.comp (ContinuousLinearMap.fst ℝ V W))-
    Q.comp (ContinuousLinearMap.snd ℝ V W)).prod
    ((P.comp (ContinuousLinearMap.fst ℝ V W))+
      A.comp (ContinuousLinearMap.snd ℝ V W))

noncomputable def memoryFeedbackKernel (A : W →L[ℝ] W)
    (P : V →L[ℝ] W) (Q : W →L[ℝ] V) (t : ℝ) : V →L[ℝ] V :=
  Q.comp ((flow A t).comp P)

noncomputable def feedbackReadout (D : V →L[ℝ] V) (A : W →L[ℝ] W)
    (P : V →L[ℝ] W) (Q : W →L[ℝ] V) (v : V) (t : ℝ) : V :=
  (flow (feedbackGenerator D A P Q) t (v,0)).1

noncomputable def feedbackHidden (D : V →L[ℝ] V) (A : W →L[ℝ] W)
    (P : V →L[ℝ] W) (Q : W →L[ℝ] V) (v : V) (t : ℝ) : W :=
  (flow (feedbackGenerator D A P Q) t (v,0)).2

/-- Actual finite autonomous feedback response obeys the causal memory ODE
with the actual hidden impulse, not an independently supplied convolution. -/
theorem feedback_exact_memory (D : V →L[ℝ] V) (A : W →L[ℝ] W)
    (P : V →L[ℝ] W) (Q : W →L[ℝ] V) (v : V) :
    let X := feedbackReadout D A P Q v
    let H := feedbackHidden D A P Q v
    X 0=v ∧ H 0=0 ∧ Continuous X ∧ Continuous H ∧
      (∀ t,HasDerivAt H (A (H t)+P (X t)) t) ∧
      (∀ t≥0, HasDerivAt X (D (X t)-∫ s in 0..t,memoryFeedbackKernel A P Q (t-s) (X s)) t) := by
  intro X H
  let M := feedbackGenerator D A P Q
  let Y := fun t => flow M t (v,0)
  have hY (t : ℝ) : HasDerivAt Y (M (Y t)) t := by
    simpa only [Y,ContinuousLinearMap.mul_apply,map_zero,add_zero] using
      (flow_derivative M t).clm_apply (hasDerivAt_const t (v,(0:W)))
  have hY₁ (t : ℝ) : HasDerivAt X (D (X t)-Q (H t)) t := by
    let L := ContinuousLinearMap.fst ℝ V W
    have h := L.hasFDerivAt.comp_hasDerivAt t (hY t)
    simpa [L,M,Y,X,H,feedbackReadout,feedbackHidden,feedbackGenerator,ContinuousLinearMap.prod_apply]
      using h
  have hY₂ (t : ℝ) : HasDerivAt H (A (H t)+P (X t)) t := by
    let L := ContinuousLinearMap.snd ℝ V W
    have h := L.hasFDerivAt.comp_hasDerivAt t (hY t)
    simpa [L,M,Y,X,H,feedbackReadout,feedbackHidden,feedbackGenerator,ContinuousLinearMap.prod_apply,add_comm]
      using h
  have h0X : X 0=v := by simp [X,feedbackReadout,flow_zero]
  have h0H : H 0=0 := by simp [H,feedbackHidden,flow_zero]
  have hcX : Continuous X := continuous_iff_continuousAt.mpr fun t => (hY₁ t).continuousAt
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hY₂ t).continuousAt
  refine ⟨h0X,h0H,hcX,hcH,hY₂,?_⟩
  intro t ht
  let F : ℝ → W := fun s => P (X s)
  have hcF : Continuous F := P.continuous.comp hcX
  have hB := duhamel A H F t ht (fun s _ => hY₂ s) hcF.continuousOn
  simp only [h0H,map_zero,zero_add] at hB
  have hi : IntervalIntegrable (fun s => flow A (t-s) (F s)) volume 0 t :=
    (((flow_continuous A).comp (continuous_const.sub continuous_id)).clm_apply hcF).intervalIntegrable 0 t
  have he : Q (H t) = ∫ s in 0..t,memoryFeedbackKernel A P Q (t-s) (X s) := by
    rw [hB,←Q.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro s _
    rfl
  rw [←he]
  exact hY₁ t

#print axioms feedback_exact_memory

end MZResidue.FiniteAuxiliary
