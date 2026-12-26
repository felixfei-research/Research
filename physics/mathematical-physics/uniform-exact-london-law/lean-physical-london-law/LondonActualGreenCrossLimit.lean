import LondonActualGreenCutoff

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonGreenCross (Φ:E→ℝ)(F g:E→E)(t:ℝ)(x:E):ℝ:=
  Φ x * inner ℝ (F x) (londonGreenCutGrad g t x)

theorem actual_london_green_cross_dom
    (Φ:E→ℝ)(F g:E→E)
    (hgIn:∀x,‖x‖≤1→g x=0)(hgOut:∀x,2≤‖x‖→g x=0)
    {A B C R t:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)
    (hΦ:∀x,R≤‖x‖→|Φ x|≤A*‖x‖⁻¹)
    (hF:∀x,R≤‖x‖→‖F x‖≤B*(‖x‖⁻¹)^2)
    (hg:∀x,‖g x‖≤C)(ht:0<t)(ht1:1≤t)(htR:R≤t)(x:E):
    ‖londonGreenCross Φ F g t x‖≤
      (closedBall (0:E) 1)ᶜ.indicator (fun x=>2*A*B*C*(‖x‖⁻¹)^4) x:=by
  have hn:‖t⁻¹ • x‖=‖x‖/t:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    ring
  by_cases hi:‖x‖≤t
  · have H:‖t⁻¹ • x‖≤1:=by rw [hn]; exact (div_le_iff₀ ht).2 (by simpa using hi)
    simp only [londonGreenCross,londonGreenCutGrad,hgIn _ H,smul_zero,inner_zero_right,mul_zero,norm_zero]
    exact indicator_nonneg (fun _ _=>by positivity) _
  by_cases ho:2*t≤‖x‖
  · have H:2≤‖t⁻¹ • x‖:=by rw [hn]; exact (le_div_iff₀ ht).2 ho
    simp only [londonGreenCross,londonGreenCutGrad,hgOut _ H,smul_zero,inner_zero_right,mul_zero,norm_zero]
    exact indicator_nonneg (fun _ _=>by positivity) _
  have hx:t<‖x‖:=lt_of_not_ge hi
  have hxpos:0<‖x‖:=ht.trans hx
  have hR:R≤‖x‖:=htR.trans hx.le
  have hxmem:x∈(closedBall (0:E) 1)ᶜ:=by
    simp only [mem_compl_iff,mem_closedBall,dist_zero_right]
    exact not_le.mpr (ht1.trans_lt hx)
  rw [indicator_of_mem hxmem]
  have hInv:t⁻¹≤2*‖x‖⁻¹:=by
    have hxy:‖x‖≤2*t:=(lt_of_not_ge ho).le
    have H:=inv_anti₀ hxpos hxy
    have hh:(2*t)⁻¹= t⁻¹/2:=by field_simp [ht.ne']
    rw [hh] at H
    linarith
  have hG:‖londonGreenCutGrad g t x‖≤2*C*‖x‖⁻¹:=by
    unfold londonGreenCutGrad
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    calc
      t⁻¹*‖g (t⁻¹ • x)‖≤t⁻¹*C:=mul_le_mul_of_nonneg_left (hg _) (inv_nonneg.mpr ht.le)
      _≤(2*‖x‖⁻¹)*C:=mul_le_mul_of_nonneg_right hInv hC
      _=2*C*‖x‖⁻¹:=by ring
  unfold londonGreenCross
  rw [norm_mul,Real.norm_eq_abs (Φ x)]
  calc
    |Φ x| *‖inner ℝ (F x) (londonGreenCutGrad g t x)‖≤
      |Φ x| *(‖F x‖*‖londonGreenCutGrad g t x‖):=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
    _≤(A*‖x‖⁻¹)*(B*(‖x‖⁻¹)^2*(2*C*‖x‖⁻¹)):=by
      apply mul_le_mul (hΦ x hR) (mul_le_mul (hF x hR) hG (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _=2*A*B*C*(‖x‖⁻¹)^4:=by ring

/-- The actual cutoff cross integral tends to zero by domination by
the genuine integrable inverse-fourth physical tail, not an
assumed boundary-flux limit. -/
theorem actual_london_green_cross_limit
    (hDim:Module.finrank ℝ E=3)(Φ:E→ℝ)(F g:E→E)
    (hΦc:Continuous Φ)(hFc:Continuous F)(hgc:Continuous g)
    (hgIn:∀x,‖x‖≤1→g x=0)(hgOut:∀x,2≤‖x‖→g x=0)
    {A B C R:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)
    (hΦ:∀x,R≤‖x‖→|Φ x|≤A*‖x‖⁻¹)
    (hF:∀x,R≤‖x‖→‖F x‖≤B*(‖x‖⁻¹)^2)
    (hg:∀x,‖g x‖≤C):
    (∀t:ℝ,1≤t→R≤t→Integrable (londonGreenCross Φ F g t) μ) ∧
      Tendsto (fun t:ℝ=>∫x,londonGreenCross Φ F g t x ∂μ) atTop (𝓝 0):=by
  let bd:=(closedBall (0:E) 1)ᶜ.indicator (fun x=>2*A*B*C*(‖x‖⁻¹)^4)
  have hb:Integrable bd μ:=(integrable_indicator_iff measurableSet_closedBall.compl).mpr
    ((actual_london_inverse_fourth_tail_integrable μ hDim).const_mul _)
  have hCont(t:ℝ):Continuous (londonGreenCross Φ F g t):=by
    unfold londonGreenCross londonGreenCutGrad
    fun_prop
  have hI(t:ℝ)(ht:1≤t)(htr:R≤t):Integrable (londonGreenCross Φ F g t) μ:=
    hb.mono' (hCont _).aestronglyMeasurable
      (Eventually.of_forall (actual_london_green_cross_dom Φ F g hgIn hgOut hA hB hC hΦ hF hg (zero_lt_one.trans_le ht) ht htr))
  refine ⟨hI,?_⟩
  have H:Tendsto (fun t:ℝ=>∫x,londonGreenCross Φ F g t x ∂μ) atTop (𝓝 (∫_x:E,(0:ℝ) ∂μ)):=by
    refine tendsto_integral_filter_of_dominated_convergence bd ?_ ?_ hb ?_
    · exact Eventually.of_forall (fun t=>(hCont t).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop R] with t ht htr
      exact Eventually.of_forall (actual_london_green_cross_dom Φ F g hgIn hgOut hA hB hC hΦ hF hg (zero_lt_one.trans_le ht) ht htr)
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ‖x‖] with t ht hx
      have htpos:0<t:=zero_lt_one.trans_le ht
      have H:‖t⁻¹ • x‖≤1:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr htpos)]
        have HH:‖x‖/t≤1:=(div_le_iff₀ htpos).2 (by simpa using hx)
        simpa [div_eq_mul_inv,mul_comm] using HH
      simp [londonGreenCross,londonGreenCutGrad,hgIn _ H]
  simpa using H

#print axioms actual_london_green_cross_dom
#print axioms actual_london_green_cross_limit
end
end LondonLower
