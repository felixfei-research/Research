import RobinDilationOperator
import SteklovDilationStrong

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

theorem dilation_tendsto (c z : Point dim) :
    Tendsto (fun n=>dilation c (SharpSteklov.steklovScale n) z) atTop (𝓝 z) := by
  simpa [dilation] using
    ((tendsto_const_nhds (x:=c)).add (SharpSteklov.steklov_scale_tendsto.smul_const (z-c)))

theorem dilation_boundedContinuous_strong (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (f : BoundedContinuousFunction (Point dim) ℝ) :
    Tendsto (fun n=>dilationOp K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
      ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous).toLp f)) atTop
      (𝓝 ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous).toLp f)) := by
  let μ:=BulkMeasure K.carrier
  let F (n : ℕ) (z : Point dim):=(f (dilation c (SharpSteklov.steklovScale n) z)-f z)^2
  have hF (n : ℕ) : Continuous (F n) := by
    unfold F
    exact ((f.continuous.comp (dilation_continuous c _)).sub f.continuous).pow 2
  have hbound (n : ℕ) (z : Point dim) : ‖F n z‖≤(2*‖f‖)^2 := by
    have h : ‖f (dilation c (SharpSteklov.steklovScale n) z)-f z‖≤2*‖f‖ := (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (dilation c (SharpSteklov.steklovScale n) z),f.norm_coe_le_norm z])
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using h) 2
  have hlim (z : Point dim) : Tendsto (fun n=>F n z) atTop (𝓝 0) := by
    have H: Tendsto (fun n=>f (dilation c (SharpSteklov.steklovScale n) z)) atTop (𝓝 (f z)) :=
      (f.continuous.continuousAt.tendsto.comp (dilation_tendsto c z))
    simpa [F] using (H.sub (tendsto_const_nhds (x:=f z))).pow 2
  have HI := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _=>0)
    (fun _=>(2*‖f‖)^2) (fun n=>(hF n).aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_of_all _ (hbound n)) (ae_of_all _ hlim)
  simp only [integral_zero] at HI
  have Hdist (n : ℕ) :
      dist (dilationOp K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
        ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous).toLp f))
      ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous).toLp f)=Real.sqrt (∫ z,F n z ∂μ) := by
    rw [dist_eq_norm]
    change ‖dilationOpFun K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
      ((cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous).toLp f)-_‖=_
    rw [dilation_op_actual,←MemLp.toLp_sub]
    have hd := (dilation_memLp K hc (SharpSteklov.steklov_scale_pos n) (SharpSteklov.steklov_scale_lt_one n)
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous)).sub (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet f.continuous)
    have he : (∫ z,F n z ∂μ)=‖hd.toLp ((f:Point dim→ℝ) ∘ dilation c (SharpSteklov.steklovScale n)-(f:Point dim→ℝ))‖^2 :=
      (EndoConnected.endo_memLp_norm_sq hd).symm
    rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Hdist]
  simpa only [Real.sqrt_zero] using HI.sqrt

#print axioms dilation_boundedContinuous_strong
end RobinFull
