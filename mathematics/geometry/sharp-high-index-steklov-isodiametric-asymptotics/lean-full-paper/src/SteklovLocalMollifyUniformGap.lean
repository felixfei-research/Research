import SteklovLocalJensenGap
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_smooth_mollify_uniform_gap (K : DiameterAlignedBody) (c : Plane)
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1) (hε : 0<ε)
    (hMargin : ∀ z∈K.carrier,closedBall (steklovDilation c s z) ε⊆interior K.carrier)
    {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ z in interior K.carrier,ENNReal.ofReal ((u (steklovDilation c s z)-
      steklovMollify ε hε ((interior K.carrier).indicator u) (steklovDilation c s z))^2)) ≤
      ENNReal.ofReal (8*ε^2)*steklovSmoothEnergy K u := by
  let μ:=steklovInteriorVolume K
  let T:=steklovDilation c s
  let k:=steklovMollKernel ε hε
  let F : Plane×Plane→ℝ≥0∞:=fun p=>ENNReal.ofReal (k p.2)*ENNReal.ofReal ((u (T p.1)-u (T p.1-p.2))^2)
  have hT := steklov_dilation_continuous c s
  have hk := (steklov_moll_kernel_smooth ε hε).continuous
  have hF : Measurable F := by
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp (hk.measurable.comp measurable_snd)
    · exact ENNReal.measurable_ofReal.comp (((hu.continuous.comp (hT.comp continuous_fst)).sub
        (hu.continuous.comp ((hT.comp continuous_fst).sub continuous_snd))).measurable.pow_const 2)
  have Hpt (z : Plane) (hz : z∈interior K.carrier) :
      ENNReal.ofReal ((u (T z)-steklovMollify ε hε ((interior K.carrier).indicator u) (T z))^2)
        ≤∫⁻ t,F (z,t) := by
    have H:=ENNReal.ofReal_le_ofReal (steklov_local_mollify_gap_point K hε (hMargin z (interior_subset hz)) hu.continuous)
    have hC : Continuous (fun t=>k t*(u (T z)-u (T z-t))^2) :=
      hk.mul ((continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).pow 2)
    have hComp : HasCompactSupport (fun t=>k t*(u (T z)-u (T z-t))^2) :=
      by
        apply (steklov_moll_kernel_compact ε hε).mono
        intro x hx
        by_contra h
        exact hx (by simp [k,Function.notMem_support.mp h])
    rw [ofReal_integral_eq_lintegral_ofReal (hC.integrable_of_hasCompactSupport hComp)] at H
    · have E : (fun t=>ENNReal.ofReal (k t*(u (T z)-u (T z-t))^2))=fun t=>F (z,t) := by
        funext t; exact ENNReal.ofReal_mul (steklov_moll_kernel_nonneg ε hε t)
      rw [E] at H
      exact H
    · exact ae_of_all _ fun t=>mul_nonneg (steklov_moll_kernel_nonneg ε hε t) (sq_nonneg _)
  calc
    _ ≤ ∫⁻ z in interior K.carrier,∫⁻ t,F (z,t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
      exact Hpt z hz
    _ = ∫⁻ t,∫⁻ z in interior K.carrier,F (z,t) := by
      rw [lintegral_lintegral (μ:=μ) (ν:=volume) (f:=fun z t=>F (z,t)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ∫⁻ t,ENNReal.ofReal (k t)*(ENNReal.ofReal (8*ε^2)*steklovSmoothEnergy K u) := by
      apply lintegral_mono
      intro t
      change (∫⁻ z,ENNReal.ofReal (k t)*ENNReal.ofReal ((u (T z)-u (T z-t))^2) ∂μ)≤_
      have hcur : Measurable (fun z=>ENNReal.ofReal ((u (T z)-u (T z-t))^2)) :=
        ENNReal.measurable_ofReal.comp (((hu.continuous.comp hT).sub (hu.continuous.comp (hT.sub continuous_const))).measurable.pow_const 2)
      rw [lintegral_const_mul _ hcur]
      by_cases hkt:k t=0
      · simp [hkt]
      · apply mul_le_mul_left'
        have ht : ‖t‖≤ε := by
          have h := steklov_moll_kernel_support ε hε hkt
          exact le_of_lt (by simpa [mem_ball,dist_zero_right] using h)
        apply (steklov_local_smooth_integrated_gap K c hs hs1 hMargin hu t ht).trans
        gcongr
    _ = _ := by
      have hkm : Measurable (fun t=>ENNReal.ofReal (k t)) := ENNReal.measurable_ofReal.comp hk.measurable
      rw [lintegral_mul_const _ hkm]
      have hki : Integrable k := (steklovMollBump ε hε).integrable_normed
      rw [←ofReal_integral_eq_lintegral_ofReal hki
        (ae_of_all _ (steklov_moll_kernel_nonneg ε hε)),steklov_moll_kernel_integral ε hε,ENNReal.ofReal_one,one_mul]
#print axioms steklov_smooth_mollify_uniform_gap
end SharpSteklov
