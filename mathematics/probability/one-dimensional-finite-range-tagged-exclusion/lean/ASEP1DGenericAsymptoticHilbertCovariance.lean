import ASEPActualPalmMarkedPhysicalCenteredMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000

theorem genericAsymptoticHilbertCovarianceTransfer {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q X Y:NNReal→H) (a b c:ℝ) (ha:0≤a) (hb:0≤b)
    (hX:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖X T‖^2) atTop (𝓝 a)) (hY:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖Y T‖^2) atTop (𝓝 b))
    (hXY:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*inner ℝ (X T) (Y T)) atTop (𝓝 c))
    (hP:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖P T-X T‖^2) atTop (𝓝 0))
    (hQ:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖Q T-Y T‖^2) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*inner ℝ (P T) (Q T)) atTop (𝓝 c):=by
  let s:=fun T:NNReal=>(Real.sqrt (T:ℝ))⁻¹
  let U:=fun T=>s T • (P T-X T)
  let V:=fun T=>s T • (Q T-Y T)
  let A:=fun T=>s T • X T
  let B:=fun T=>s T • Y T
  have hs(T:NNReal):s T^2=(T:ℝ)⁻¹:=by unfold s;rw [inv_pow];exact congrArg (fun x:ℝ=>x⁻¹) (Real.sq_sqrt T.2)
  have hU:Tendsto (fun T=>‖U T‖) atTop (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hP
    simp only [Function.comp_apply,Real.sqrt_zero] at H
    apply H.congr'
    filter_upwards [] with T
    unfold U
    simp only [Function.comp_apply]
    rw [show (T:ℝ)⁻¹*‖P T-X T‖^2=‖s T • (P T-X T)‖^2 by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs]]
    exact Real.sqrt_sq (norm_nonneg _)
  have hV:Tendsto (fun T=>‖V T‖) atTop (𝓝 0):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hQ
    simp only [Function.comp_apply,Real.sqrt_zero] at H
    apply H.congr'
    filter_upwards [] with T
    unfold V
    simp only [Function.comp_apply]
    rw [show (T:ℝ)⁻¹*‖Q T-Y T‖^2=‖s T • (Q T-Y T)‖^2 by rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs]]
    exact Real.sqrt_sq (norm_nonneg _)
  have hA:Tendsto (fun T=>‖A T‖) atTop (𝓝 (Real.sqrt a)):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hX
    apply H.congr
    intro T
    unfold A
    rw [Function.comp_apply,←hs,←Real.sqrt_sq (norm_nonneg (s T • X T)),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hB:Tendsto (fun T=>‖B T‖) atTop (𝓝 (Real.sqrt b)):=by
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp hY
    apply H.congr
    intro T
    unfold B
    rw [Function.comp_apply,←hs,←Real.sqrt_sq (norm_nonneg (s T • Y T)),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hAB:Tendsto (fun T=>inner ℝ (A T) (B T)) atTop (𝓝 c):=by
    apply hXY.congr
    intro T
    unfold A B
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two,hs]
  have hW:Tendsto (fun T=>‖U T‖*‖V T‖+‖U T‖*‖B T‖+‖A T‖*‖V T‖+|inner ℝ (A T) (B T)-c|) atTop (𝓝 0):=by
    have H:Tendsto (fun T=>|inner ℝ (A T) (B T)-c|) atTop (𝓝 0):=by simpa using (hAB.sub_const c).abs
    simpa using (((hU.mul hV).add (hU.mul hB)).add (hA.mul hV)).add H
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hW.eventually (eventually_lt_nhds hε),eventually_ge_atTop (1:NNReal)] with T ht h1
  have hT:0<T:=zero_lt_one.trans_le h1
  have hPU:s T • P T=U T+A T:=by unfold U A;rw [smul_sub,sub_add_cancel]
  have hQV:s T • Q T=V T+B T:=by unfold V B;rw [smul_sub,sub_add_cancel]
  have H:(T:ℝ)⁻¹*inner ℝ (P T) (Q T)-c=inner ℝ (U T) (V T)+inner ℝ (U T) (B T)+inner ℝ (A T) (V T)+(inner ℝ (A T) (B T)-c):=by
    have h1':inner ℝ (s T • P T) (s T • Q T)=(T:ℝ)⁻¹*inner ℝ (P T) (Q T):=by
      rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two,hs]
    rw [←h1',hPU,hQV,inner_add_left,inner_add_right,inner_add_right]
    ring
  rw [Real.dist_eq,H]
  have hu:=norm_inner_le_norm (𝕜:=ℝ) (U T) (V T)
  have hv:=norm_inner_le_norm (𝕜:=ℝ) (U T) (B T)
  have hw:=norm_inner_le_norm (𝕜:=ℝ) (A T) (V T)
  simp only [Real.norm_eq_abs] at hu hv hw
  have hbound:=abs_add_le (inner ℝ (U T) (V T)+inner ℝ (U T) (B T)) (inner ℝ (A T) (V T))
  have hbound2:=abs_add_le (inner ℝ (U T) (V T)) (inner ℝ (U T) (B T))
  have hbound3:=abs_add_le (inner ℝ (U T) (V T)+inner ℝ (U T) (B T)+inner ℝ (A T) (V T)) (inner ℝ (A T) (B T)-c)
  linarith
#print axioms genericAsymptoticHilbertCovarianceTransfer
end
end ASEP1D
