import ASEPActualPalmBoundedProcessVariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmAbsLagIntegralSplit (c:ℝ→ℝ) (hc:ContinuousOn c (Ici 0)) (T s:ℝ) (hs:0≤s) (hst:s≤T):
    (∫r in 0..T,c |r-s|)=(∫u in 0..s,c u)+(∫u in 0..(T-s),c u):=by
  have hC:Continuous (fun r:ℝ=>|r-s|):=(continuous_id.sub continuous_const).abs
  have hf:Continuous (fun r=>c |r-s|):=hc.comp_continuous hC (fun r=>by exact Set.mem_Ici.mpr (abs_nonneg _))
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s T)]
  congr 1
  · calc
      _=∫r in 0..s,c (s-r):=by
        apply intervalIntegral.integral_congr
        intro r hr;rw [uIcc_of_le hs] at hr
        change c |r-s|=c (s-r)
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr.2)]
      _=_:=by simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left (a:=0) (b:=s) c s
  · calc
      _=∫r in s..T,c (r-s):=by
        apply intervalIntegral.integral_congr
        intro r hr;rw [uIcc_of_le hst] at hr
        change c |r-s|=c (r-s)
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
      _=_:=by simpa only [sub_self] using intervalIntegral.integral_comp_sub_right (a:=s) (b:=T) c s

theorem actualPalmCesaroPrimitiveUniform (c:ℝ→ℝ) (C:ℝ) (hC:0≤C) (hb:∀u≥0,|c u|≤C)
    (hlim:Tendsto (fun T:ℝ=>T⁻¹*(∫u in 0..T,c u)) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃K:ℝ,0≤K∧∀u≥0,|(∫v in 0..u,c v)|≤K+ε*u:=by
  intro ε hε
  obtain ⟨R,hR⟩:=Metric.tendsto_atTop.mp hlim ε hε
  let R':ℝ:=max 1 R
  have hR':0<R':=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C*R',mul_nonneg hC hR'.le,?_⟩
  intro u hu
  rcases le_total u R' with h|h
  · have H:|(∫v in 0..u,c v)|≤C*u:=by
      have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=u) (C:=C) (f:=c)
        (fun x hx=>by rw [uIoc_of_le hu] at hx;rw [Real.norm_eq_abs];exact hb x hx.1.le)
      simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hu] using H
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left h hC])
  · have hu0:0<u:=hR'.trans_le h
    have H:=hR u ((le_max_right _ _).trans h)
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hu0)] at H
    have H':|(∫v in 0..u,c v)|≤ε*u:=by
      rw [inv_mul_eq_div,div_lt_iff₀ hu0] at H
      exact H.le
    exact H'.trans (by nlinarith [mul_nonneg hC hR'.le])

theorem actualPalmCesaroAbsLagDoubleIntegralZero (c:ℝ→ℝ) (hc:ContinuousOn c (Ici 0)) (C:ℝ) (hC:0≤C)
    (hb:∀u≥0,|c u|≤C) (hlim:Tendsto (fun T:ℝ=>T⁻¹*(∫u in 0..T,c u)) atTop (𝓝 0)):
    Tendsto (fun T:ℝ=>T⁻¹^2*(∫s in 0..T,∫r in 0..T,c |r-s|)) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK,HK⟩:=actualPalmCesaroPrimitiveUniform c C hC hb hlim (ε/4) (by positivity)
  refine ⟨max 1 (4*K/ε+1),fun T hT=>?_⟩
  have hT0:0<T:=zero_lt_one.trans_le ((le_max_left _ _).trans hT)
  have hTK:4*K/ε<T:=lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans hT)
  have hsmall:2*K/T<ε/2:=by
    rw [div_lt_iff₀ hT0]
    have H:= (div_lt_iff₀ hε).mp hTK
    nlinarith
  have hB:|(∫s in 0..T,∫r in 0..T,c |r-s|)|≤(2*K+ε/2*T)*T:=by
    have HB:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=2*K+ε/2*T) (f:=fun s=>∫r in 0..T,c |r-s|) (fun s hs=>by
      rw [uIoc_of_le hT0.le] at hs
      change |(∫r in 0..T,c |r-s|)|≤_
      rw [actualPalmAbsLagIntegralSplit c hc T s hs.1.le hs.2]
      calc
        _≤|(∫u in 0..s,c u)|+|(∫u in 0..(T-s),c u)|:=abs_add_le _ _
        _≤K+(ε/4)*s+(K+(ε/4)*(T-s)):=add_le_add (HK s hs.1.le) (HK (T-s) (sub_nonneg.mpr hs.2))
        _≤_:=by nlinarith)
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos hT0] using HB
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _≤T⁻¹^2*((2*K+ε/2*T)*T):=mul_le_mul_of_nonneg_left hB (sq_nonneg _)
    _=2*K/T+ε/2:=by field_simp
    _<ε:=by linarith

#print axioms actualPalmAbsLagIntegralSplit
#print axioms actualPalmCesaroPrimitiveUniform
#print axioms actualPalmCesaroAbsLagDoubleIntegralZero
end
end ASEPTwoPin
