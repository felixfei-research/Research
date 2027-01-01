import RobinGradientEnergy

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace RobinFull
variable {dim : ℕ}

theorem dilation_smooth_point_gap {c z : Point dim} {R : ℝ} (hR : 0≤R)
    (hz : ‖z-c‖≤R) {u : Point dim → ℝ} (hu : ContDiff ℝ 1 u)
    {s : ℝ} (hs : s<1) :
    (u z-u (dilation c s z))^2 ≤
      R^2*(1-s)*(∫ t in s..1,gradientSq u (dilation c t z)) := by
  let f (t : ℝ) := u (dilation c t z)
  let df (t : ℝ) := fderiv ℝ u (dilation c t z) (z-c)
  have hC : Continuous (fun t => dilation c t z) := by unfold dilation; fun_prop
  have hf : Continuous f := hu.continuous.comp hC
  have hd : Continuous df := ((hu.continuous_fderiv (by norm_num)).comp hC).clm_apply continuous_const
  have hderiv (t : ℝ) : HasDerivAt f (df t) t := by
    have hg : HasDerivAt (fun t => dilation c t z) (z-c) t := by
      unfold dilation
      simpa using ((hasDerivAt_id t).smul_const (z-c)).const_add c
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hg
  have H := SharpSteklov.steklov_interval_FTC_gap hs f df hf hd hderiv
  have he : dilation c 1 z=z := by simp [dilation]
  change (u (dilation c 1 z)-u (dilation c s z))^2≤_ at H
  rw [he] at H
  apply H.trans
  have hI : (∫ t in s..1,(df t)^2) ≤ ∫ t in s..1,R^2*gradientSq u (dilation c t z) := by
    apply intervalIntegral.integral_mono_on hs.le
    · exact (hd.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul ((gradient_sq_continuous hu).comp hC)).intervalIntegrable _ _
    intro t ht
    exact derivative_radius_bound hR hz _
  rw [intervalIntegral.integral_const_mul] at hI
  calc
    _ ≤ (1-s)*(R^2*∫ t in s..1,gradientSq u (dilation c t z)) :=
      mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hs.le)
    _ = _ := by ring

theorem region_radius_bound (K : Region dim) (c : Point dim) :
    ∃ R : ℝ,0≤R ∧ ∀ z∈K.carrier, ‖z-c‖≤R := by
  obtain ⟨R,hR⟩ := (K.compactClosure.image (continuous_id.sub continuous_const : Continuous (fun z : Point dim => z-c))).isBounded.exists_norm_le
  refine ⟨max R 0,le_max_right _ _,fun z hz => ?_⟩
  exact (hR _ (mem_image_of_mem (fun z : Point dim => z-c) (subset_closure hz))).trans (le_max_left _ _)

#print axioms dilation_smooth_point_gap
#print axioms region_radius_bound
end RobinFull
