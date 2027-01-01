import RobinFiniteSupportStrong
import RobinBoundarySurplusExtremes
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1200000
theorem interval_weight_memLp_norm {f:ℝ→ℝ} (hf:Measurable f) {l r M:ℝ} (hlr:l≤r) (hM:0≤M)
    (hB:∀ᵐ x ∂(volume:Measure ℝ),|f x|≤M) (hS:∀ᵐ x ∂(volume:Measure ℝ),x∉Icc l r→f x=0):
    ∃ h:MemLp f 2 (volume:Measure ℝ),‖h.toLp f‖≤M*Real.sqrt (r-l) := by
  have h:=finite_support_weight_memLp (volume:Measure ℝ) measurableSet_Icc (isCompact_Icc.measure_lt_top) hf.aestronglyMeasurable hB hS
  refine ⟨h,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤M*Real.sqrt (r-l))).mp
  rw [EndoConnected.endo_Lp_norm_sq,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hlr)]
  have hI:Integrable ((Icc l r).indicator (fun _=>M^2)) (volume:Measure ℝ):=(integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  have hI':Integrable (fun x=>(h.toLp f x)^2) (volume:Measure ℝ):=(Lp.memLp _).integrable_sq
  have H:=integral_mono_ae hI' hI (by
    filter_upwards [h.coeFn_toLp,hB,hS] with x hx hb hs
    change h.toLp f x=f x at hx
    rw [hx]
    by_cases hX:x∈Icc l r
    · rw [indicator_of_mem hX]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    · rw [indicator_of_notMem hX,hs hX,zero_pow (by norm_num : 2≠0)])
  rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),smul_eq_mul,mul_comm] at H
  exact H
theorem lp_surplus_pair_error {p:ℕ→ℝ} {p₀:ℝ} (hp:∀ n,0<p n) (hp₀:0<p₀) (hP:Tendsto p atTop (𝓝 p₀))
    (T B:ℕ→Lp ℝ 2 (volume:Measure ℝ)) (b:Lp ℝ 2 volume)
    (hB:Tendsto B atTop (𝓝 b)) {C:ℝ} (hC:0≤C) (hT:∀ n,p n*‖T n‖^2≤C) :
    Tendsto (fun n=>(∫ x,B n x*T n x)-(∫ x,b x*T n x)) atTop (𝓝 0) := by
  have hpN:=hP.eventually_const_lt (show p₀/2<p₀ by linarith)
  have hNorm:Tendsto (fun n=>‖B n-b‖*Real.sqrt (C/(p₀/2))) atTop (𝓝 0):=by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hB).mul_const (Real.sqrt (C/(p₀/2)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hNorm
  filter_upwards [hpN] with n hn
  have hEq:(∫ x,B n x*T n x)-(∫ x,b x*T n x)=∫ x,(B n-b) x*T n x:=by
    have h1:Integrable (fun x=>B n x*T n x) volume:=(Lp.memLp (B n)).integrable_mul (Lp.memLp (T n))
    have h2:Integrable (fun x=>b x*T n x) volume:=(Lp.memLp b).integrable_mul (Lp.memLp (T n))
    rw [←integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (B n) b] with x hx
    change (B n-b) x=B n x-b x at hx
    rw [hx];ring
  rw [hEq,Real.norm_eq_abs]
  have H:=lp_trace_weighted_bound volume (p n) (hp n) (T n) (B n-b) hC (hT n)
  exact H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC (by linarith) hn.le)) (norm_nonneg _))
#print axioms interval_weight_memLp_norm
#print axioms lp_surplus_pair_error
end RobinFull
