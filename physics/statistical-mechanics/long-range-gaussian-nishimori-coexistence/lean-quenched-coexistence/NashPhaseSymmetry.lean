import NashSpinPhases
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma spinLimit_shift (s : InfiniteSpin) : spinLimit (spinMove 1 s)=spinLimit s := by
  let J : Disorder := fun _=>0
  have H := oscUpper_invariant (jointMove (D:=ℝ) 1) (f:=spinAtOrigin)
    (C:=1) zero_le_one (fun p=>(sign_abs (p.2 0)).le) (J,s)
  change magnetizationLimit (jointMove (D:=ℝ) 1 (J,s))=spinLimit s at H
  rw [show jointMove (D:=ℝ) 1 (J,s)=(disorderMove 1 J,spinMove 1 s) from rfl,
    magnetizationLimit_onlySpin] at H
  exact H

lemma spinMean_shift_difference (s : InfiniteSpin) :
    Tendsto (fun n=>spinMean (spinMove 1 s) n-spinMean s n) atTop (𝓝 0) := by
  let J : Disorder := fun _=>0
  apply squeeze_zero_norm (fun n=>?_)
    (by simpa using tendsto_inverse_atTop_nhds_zero_nat.const_mul (2:ℝ))
  change ‖spatialMean (jointMove (D:=ℝ) 1 (J,s)) n-spatialMean (J,s) n‖≤_
  rw [spatialMean_is_average,spatialMean_is_average,birkhoffAverage_apply_sub_birkhoffAverage,smul_eq_mul,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
  have H := abs_sub (spinAtOrigin ((jointMove (D:=ℝ) 1)^[n] (J,s))) (spinAtOrigin (J,s))
  unfold spinAtOrigin at H ⊢
  rw [sign_abs,sign_abs] at H
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

lemma positive_phase_shift : spinMove 1 ⁻¹' positiveSpinPhase=positiveSpinPhase := by
  ext s
  have H := spinMean_shift_difference s
  have E := spinLimit_shift s
  change (Tendsto (spinMean (spinMove 1 s)) atTop (𝓝 (spinLimit (spinMove 1 s))) ∧ _) ↔ _
  unfold positiveSpinPhase
  rw [E]
  constructor
  · intro h
    exact ⟨by simpa only [sub_sub_cancel,sub_zero] using h.1.sub H,h.2⟩
  · intro h
    exact ⟨by simpa only [sub_add_cancel,zero_add] using H.add h.1,h.2⟩

lemma negative_phase_shift : spinMove 1 ⁻¹' negativeSpinPhase=negativeSpinPhase := by
  ext s
  have H := spinMean_shift_difference s
  have E := spinLimit_shift s
  change (Tendsto (spinMean (spinMove 1 s)) atTop (𝓝 (spinLimit (spinMove 1 s))) ∧ _) ↔ _
  unfold negativeSpinPhase
  rw [E]
  constructor
  · intro h
    exact ⟨by simpa only [sub_sub_cancel,sub_zero] using h.1.sub H,h.2⟩
  · intro h
    exact ⟨by simpa only [sub_add_cancel,zero_add] using H.add h.1,h.2⟩

def spinFlip (s : InfiniteSpin) : InfiniteSpin := fun i=> !(s i)

lemma spinFlip_involution : Function.Involutive spinFlip := by intro s; funext i; simp [spinFlip]

lemma spinFlip_measurable : Measurable spinFlip :=
  measurable_pi_lambda _ fun i=>(measurable_of_finite Bool.not).comp (measurable_pi_apply i)

lemma sign_flip (b : Bool) : sign (!b)=-(sign b) := by cases b <;> norm_num [sign]

lemma spinFlip_mean (s : InfiniteSpin) (n : ℕ) : spinMean (spinFlip s) n = -spinMean s n := by
  unfold spinMean spatialMean spinFlip
  simp only [sign_flip,Finset.sum_neg_distrib,mul_neg]

lemma spinFlip_positive : spinFlip ⁻¹' positiveSpinPhase=negativeSpinPhase := by
  ext s
  change (spinFlip s∈positiveSpinPhase) ↔ s∈negativeSpinPhase
  constructor
  · intro H
    have T : Tendsto (spinMean s) atTop (𝓝 (-(spinLimit (spinFlip s)))) := by
      have h := H.1.neg
      simp_rw [spinFlip_mean,neg_neg] at h
      exact h
    have Q := spinLimit_eq_of_tendsto T
    exact ⟨Q.symm ▸ T,by rw [Q]; exact neg_lt_zero.mpr H.2⟩
  · intro H
    have T : Tendsto (spinMean (spinFlip s)) atTop (𝓝 (-(spinLimit s))) := by
      change Tendsto (fun n=>spinMean (spinFlip s) n) atTop _
      simp_rw [spinFlip_mean]
      exact H.1.neg
    have Q := spinLimit_eq_of_tendsto T
    exact ⟨Q.symm ▸ T,by rw [Q]; exact neg_pos.mpr H.2⟩

lemma spinFlip_negative : spinFlip ⁻¹' negativeSpinPhase=positiveSpinPhase := by
  rw [← spinFlip_positive,← Set.preimage_comp,spinFlip_involution.comp_self]
  rfl

end NishimoriCoexistence
