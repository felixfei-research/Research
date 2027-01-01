import RobinAlignedAxialTrialBounds
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_trim_surface_upper (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Continuous g) {a : ℝ} (ha : 0<a)
    (hS : ∀ x∉Ioo a (1-a),g x=0) :
    (∫ z,(alignedAxialFun g z)^2 ∂alignedSurface K)≤(2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2) := by
  rw [aligned_axial_surface_readout K hg (fun x hx=>hS x (fun h=>hx ⟨ha.trans h.1, h.2.trans (by linarith)⟩))]
  have hG : Integrable (fun x=>g x^2) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hB (f : ℝ→ℝ) (hm : Measurable f)
      (h : ∀ x∈Ioo a (1-a),0≤f x ∧ f x≤1+1/a) :
      (∫ x in Ioo (0:ℝ) 1,f x*g x^2)≤(1+1/a)*(∫ x in Ioo (0:ℝ) 1,g x^2) := by
    have hI : Integrable (fun x=>f x*g x^2) (volume.restrict (Ioo (0:ℝ) 1)) := by
      apply (hG.const_mul (1+1/a)).mono' (hm.aestronglyMeasurable.mul ((hg.measurable.pow_const 2).aestronglyMeasurable))
      apply ae_of_all
      intro x
      change ‖f x*g x^2‖≤(1+1/a)*g x^2
      by_cases hx : x∈Ioo a (1-a)
      · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h x hx).1 (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg _)
      · rw [hS x hx,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero,norm_zero]
    rw [←integral_const_mul]
    apply integral_mono_ae hI (hG.const_mul _)
    apply ae_of_all
    intro x
    change f x*g x^2≤(1+1/a)*g x^2
    by_cases hx : x∈Ioo a (1-a)
    · exact mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg _)
    · rw [hS x hx,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero]
  have hBound (x : ℝ) (hx : x∈Ioo a (1-a)) :
      |deriv K.roof x|≤1/a ∧ |deriv K.floor x|≤1/a := by
    have H:=aligned_roof_floor_slope_bound K ha hx
    have he:=(div_le_div_of_nonneg_right (aligned_thickness_le_one K) ha.le)
    exact ⟨H.1.trans he,H.2.trans he⟩
  have hSqrt {d : ℝ} (h : |d|≤1/a) : Real.sqrt (1+d^2)≤1+1/a := by
    have H:=pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at H
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤1+1/a)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [show 0≤1/a from by positivity]
  have hR := hB (fun x=>Real.sqrt (1+(deriv K.roof x)^2))
    (Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.roof).pow_const 2)))
    (fun x hx=>⟨Real.sqrt_nonneg _,hSqrt (hBound x hx).1⟩)
  have hF := hB (fun x=>Real.sqrt (1+(deriv K.floor x)^2))
    (Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.floor).pow_const 2)))
    (fun x hx=>⟨Real.sqrt_nonneg _,hSqrt (hBound x hx).2⟩)
  linarith
#print axioms aligned_trim_surface_upper
end RobinFull
