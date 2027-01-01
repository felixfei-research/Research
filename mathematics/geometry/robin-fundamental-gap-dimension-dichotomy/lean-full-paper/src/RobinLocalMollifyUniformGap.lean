import RobinLocalJensenGap
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000
theorem robin_smooth_mollify_uniform_gap (K : Region dim) (c : (Point dim))
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1) (hε : 0<ε)
    (hMargin : ∀ z∈closure K.carrier,closedBall (dilation c s z) ε⊆K.carrier)
    {u : (Point dim)→ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ z in K.carrier,ENNReal.ofReal ((u (dilation c s z)-
      robinMollify dim ε hε ((K.carrier).indicator u) (dilation c s z))^2)) ≤
      ENNReal.ofReal (2^dim*ε^2)*smoothEnergy K u := by
  let μ:=BulkMeasure K.carrier
  let T:=dilation c s
  let k:=robinMollKernel dim ε hε
  let F : (Point dim)×(Point dim)→ℝ≥0∞:=fun p=>ENNReal.ofReal (k p.2)*ENNReal.ofReal ((u (T p.1)-u (T p.1-p.2))^2)
  have hT := dilation_continuous c s
  have hk := (robin_moll_kernel_smooth dim ε hε).continuous
  have hF : Measurable F := by
    apply Measurable.mul
    · exact ENNReal.measurable_ofReal.comp (hk.measurable.comp measurable_snd)
    · exact ENNReal.measurable_ofReal.comp (((hu.continuous.comp (hT.comp continuous_fst)).sub
        (hu.continuous.comp ((hT.comp continuous_fst).sub continuous_snd))).measurable.pow_const 2)
  have Hpt (z : (Point dim)) (hz : z∈K.carrier) :
      ENNReal.ofReal ((u (T z)-robinMollify dim ε hε ((K.carrier).indicator u) (T z))^2)
        ≤∫⁻ t,F (z,t) := by
    have H:=ENNReal.ofReal_le_ofReal (robin_local_mollify_gap_point K hε (hMargin z (subset_closure hz)) hu.continuous)
    have hC : Continuous (fun t=>k t*(u (T z)-u (T z-t))^2) :=
      hk.mul ((continuous_const.sub (hu.continuous.comp (continuous_const.sub continuous_id))).pow 2)
    have hComp : HasCompactSupport (fun t=>k t*(u (T z)-u (T z-t))^2) :=
      by
        apply (robin_moll_kernel_compact dim ε hε).mono
        intro x hx
        by_contra h
        exact hx (by simp [k,Function.notMem_support.mp h])
    rw [ofReal_integral_eq_lintegral_ofReal (hC.integrable_of_hasCompactSupport hComp)] at H
    · have E : (fun t=>ENNReal.ofReal (k t*(u (T z)-u (T z-t))^2))=fun t=>F (z,t) := by
        funext t; exact ENNReal.ofReal_mul (robin_moll_kernel_nonneg dim ε hε t)
      rw [E] at H
      exact H
    · exact ae_of_all _ fun t=>mul_nonneg (robin_moll_kernel_nonneg dim ε hε t) (sq_nonneg _)
  calc
    _ ≤ ∫⁻ z in K.carrier,∫⁻ t,F (z,t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) K.open_carrier.measurableSet] with z hz
      exact Hpt z hz
    _ = ∫⁻ t,∫⁻ z in K.carrier,F (z,t) := by
      rw [lintegral_lintegral (μ:=μ) (ν:=volume) (f:=fun z t=>F (z,t)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ∫⁻ t,ENNReal.ofReal (k t)*(ENNReal.ofReal (2^dim*ε^2)*smoothEnergy K u) := by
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
          have h := robin_moll_kernel_support dim ε hε hkt
          exact le_of_lt (by simpa [mem_ball,dist_zero_right] using h)
        apply (local_smooth_integrated_gap K c hs hs1 hMargin hu t ht).trans
        gcongr
    _ = _ := by
      have hkm : Measurable (fun t=>ENNReal.ofReal (k t)) := ENNReal.measurable_ofReal.comp hk.measurable
      rw [lintegral_mul_const _ hkm]
      have hki : Integrable k := (robinMollBump dim ε hε).integrable_normed
      rw [←ofReal_integral_eq_lintegral_ofReal hki
        (ae_of_all _ (robin_moll_kernel_nonneg dim ε hε)),robin_moll_kernel_integral dim ε hε,ENNReal.ofReal_one,one_mul]
#print axioms robin_smooth_mollify_uniform_gap
end RobinFull
