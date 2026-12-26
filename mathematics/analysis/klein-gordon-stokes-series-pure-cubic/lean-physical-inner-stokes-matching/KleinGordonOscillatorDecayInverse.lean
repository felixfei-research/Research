import KleinGordonDecayPrimitiveInverse

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
set_option maxHeartbeats 1500000

/-- Exact decaying inverse of the orthogonal oscillatory inner operator.
The homogeneous oscillations are excluded by the real-axis decay of the
solution and its first derivative. -/
theorem oscillator_decay_integral (d d1 f : ℝ→ℂ) (ω x : ℝ) (hω : 0<ω)
    (hd : ∀ t∈Ici x,HasDerivAt d (d1 t) t)
    (hd1 : ∀ t∈Ici x,HasDerivAt d1 (f t-((ω:ℂ)^2)*d t) t)
    (hT : Tendsto d atTop (nhds 0)) (hT1 : Tendsto d1 atTop (nhds 0))
    (hf : IntegrableOn f (Ioi x)) :
    d x=∫ t in Ioi x,(Real.sin (ω*(t-x))/ω:ℝ) • f t := by
  let a : ℝ→ℝ := fun t=>Real.cos (ω*(t-x))
  let b : ℝ→ℝ := fun t=>Real.sin (ω*(t-x))/ω
  let H : ℝ→ℂ := fun t=>a t • d t-b t • d1 t
  let K : ℝ→ℂ := fun t=> -(b t • f t)
  have hder (t : ℝ) (ht : t∈Ici x) : HasDerivAt H (K t) t := by
    have hg : HasDerivAt (fun t:ℝ=>ω*(t-x)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul ω
    have ha : HasDerivAt a (-(Real.sin (ω*(t-x)))*ω) t := (Real.hasDerivAt_cos _).comp t hg
    have hb : HasDerivAt b (Real.cos (ω*(t-x))) t := by
      have hh := ((Real.hasDerivAt_sin _).comp t hg).div_const ω
      simpa [hω.ne'] using hh
    have h := (ha.smul (hd t ht)).sub (hb.smul (hd1 t ht))
    convert h using 1
    unfold K a b
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul]
    push_cast
    have hwc : (ω:ℂ)≠0 := by exact_mod_cast hω.ne'
    field_simp [hwc] <;> push_cast <;> ring_nf <;> simp <;> ring
  have hb (t : ℝ) : |b t|≤1/ω := by
    unfold b
    rw [abs_div,abs_of_pos hω]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hω.le
  have ha (t : ℝ) : |a t|≤1 := by unfold a; exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hKint : IntegrableOn K (Ioi x) := by
    apply (hf.norm.const_mul (1/ω)).mono' 
    · exact ((Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _).aestronglyMeasurable.smul hf.aestronglyMeasurable |>.neg
    · filter_upwards with t
      unfold K
      rw [norm_neg,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
  have hnorm : ∀ t,‖H t‖≤‖d t‖+(1/ω)*‖d1 t‖ := by
    intro t
    unfold H
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (ha t) (norm_nonneg (d t)))
      (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg (d1 t)))
  have hlim : Tendsto H atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have he := ((tendsto_zero_iff_norm_tendsto_zero.1 hT).add ((tendsto_zero_iff_norm_tendsto_zero.1 hT1).const_mul (1/ω)))
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) (Eventually.of_forall hnorm)
    simpa using he
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hKint hlim
  unfold K at he
  rw [integral_neg,zero_sub] at he
  have hHx : H x=d x := by unfold H a b;simp
  rw [hHx] at he
  exact (neg_inj.mp he).symm

theorem oscillator_decay_norm_le (d d1 f : ℝ→ℂ) (ω x : ℝ) (hω : 0<ω)
    (hd : ∀ t∈Ici x,HasDerivAt d (d1 t) t)
    (hd1 : ∀ t∈Ici x,HasDerivAt d1 (f t-((ω:ℂ)^2)*d t) t)
    (hT : Tendsto d atTop (nhds 0)) (hT1 : Tendsto d1 atTop (nhds 0))
    (hf : IntegrableOn f (Ioi x)) :
    ‖d x‖≤(1/ω)*∫ t in Ioi x,‖f t‖ := by
  rw [oscillator_decay_integral d d1 f ω x hω hd hd1 hT hT1 hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : IntegrableOn (fun t=> (Real.sin (ω*(t-x))/ω:ℝ) • f t) (Ioi x) := by
    apply (hf.norm.const_mul (1/ω)).mono'
    · exact ((Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _).aestronglyMeasurable.smul hf.aestronglyMeasurable
    · filter_upwards with t
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hω]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hω.le
  rw [←integral_const_mul]
  apply integral_mono_ae hi.norm (hf.norm.const_mul _)
  filter_upwards with t
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hω]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) hω.le

end KGActual
#print axioms KGActual.oscillator_decay_integral
#print axioms KGActual.oscillator_decay_norm_le
