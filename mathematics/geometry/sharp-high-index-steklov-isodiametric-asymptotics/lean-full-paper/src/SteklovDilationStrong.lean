import SteklovDilationOperator

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

def steklovScale (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)
theorem steklov_scale_pos (n : ℕ) : 0<steklovScale n := by
  unfold steklovScale
  have h : (1:ℝ)<(n:ℝ)+2 := by have := Nat.cast_nonneg (α:=ℝ) n; linarith
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h]
theorem steklov_scale_lt_one (n : ℕ) : steklovScale n<1 := by
  unfold steklovScale
  have h : 0<1/((n:ℝ)+2):=by positivity
  linarith
theorem steklov_scale_half (n : ℕ) : 1/2≤steklovScale n := by
  unfold steklovScale
  have h : (2:ℝ)≤(n:ℝ)+2:=by have := Nat.cast_nonneg (α:=ℝ) n; linarith
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h]
theorem steklov_scale_tendsto : Tendsto steklovScale atTop (𝓝 1) := by
  have H : Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have h:=tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    convert h using 1
    funext n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring
  change Tendsto (fun n : ℕ=>1-1/((n:ℝ)+2)) atTop (𝓝 1)
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H

theorem steklov_dilation_tendsto (c z : Plane) :
    Tendsto (fun n=>steklovDilation c (steklovScale n) z) atTop (𝓝 z) := by
  simpa [steklovDilation] using
    ((tendsto_const_nhds (x:=c)).add (steklov_scale_tendsto.smul_const (z-c)))

theorem steklov_dilation_boundedContinuous_strong (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (f : BoundedContinuousFunction Plane ℝ) :
    Tendsto (fun n=>steklovDilationOp K hc (steklov_scale_pos n) (steklov_scale_lt_one n)
      ((steklov_bulk_cont_memLp K f.continuous).toLp f)) atTop
      (𝓝 ((steklov_bulk_cont_memLp K f.continuous).toLp f)) := by
  let μ:=steklovInteriorVolume K
  let F (n : ℕ) (z : Plane):=(f (steklovDilation c (steklovScale n) z)-f z)^2
  have hF (n : ℕ) : Continuous (F n) := by
    unfold F
    exact ((f.continuous.comp (steklov_dilation_continuous c _)).sub f.continuous).pow 2
  have hbound (n : ℕ) (z : Plane) : ‖F n z‖≤(2*‖f‖)^2 := by
    have h : ‖f (steklovDilation c (steklovScale n) z)-f z‖≤2*‖f‖ := (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (steklovDilation c (steklovScale n) z),f.norm_coe_le_norm z])
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using h) 2
  have hlim (z : Plane) : Tendsto (fun n=>F n z) atTop (𝓝 0) := by
    have H: Tendsto (fun n=>f (steklovDilation c (steklovScale n) z)) atTop (𝓝 (f z)) :=
      (f.continuous.continuousAt.tendsto.comp (steklov_dilation_tendsto c z))
    simpa [F] using (H.sub (tendsto_const_nhds (x:=f z))).pow 2
  have HI := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _=>0)
    (fun _=>(2*‖f‖)^2) (fun n=>(hF n).aestronglyMeasurable) (integrable_const _)
    (fun n=>ae_of_all _ (hbound n)) (ae_of_all _ hlim)
  simp only [integral_zero] at HI
  have Hdist (n : ℕ) :
      dist (steklovDilationOp K hc (steklov_scale_pos n) (steklov_scale_lt_one n)
        ((steklov_bulk_cont_memLp K f.continuous).toLp f))
      ((steklov_bulk_cont_memLp K f.continuous).toLp f)=Real.sqrt (∫ z,F n z ∂μ) := by
    rw [dist_eq_norm]
    change ‖steklovDilationOpFun K hc (steklov_scale_pos n) (steklov_scale_lt_one n)
      ((steklov_bulk_cont_memLp K f.continuous).toLp f)-_‖=_
    rw [steklov_dilation_op_actual,←MemLp.toLp_sub]
    have hd := (steklov_dilation_memLp K hc (steklov_scale_pos n) (steklov_scale_lt_one n)
      (steklov_bulk_cont_memLp K f.continuous)).sub (steklov_bulk_cont_memLp K f.continuous)
    have he : (∫ z,F n z ∂μ)=‖hd.toLp ((f:Plane→ℝ) ∘ steklovDilation c (steklovScale n)-(f:Plane→ℝ))‖^2 :=
      (EndoConnected.endo_memLp_norm_sq hd).symm
    rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Hdist]
  simpa only [Real.sqrt_zero] using HI.sqrt

#print axioms steklov_scale_tendsto
#print axioms steklov_dilation_boundedContinuous_strong
end SharpSteklov
