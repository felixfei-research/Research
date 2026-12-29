import ASEPActualPalmMarkedPhysicalCenteredMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmHilbertCovarianceTransfer {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q X Y:NNReal→H) (a b c:ℝ) (ha:0≤a) (hb:0≤b)
    (hX:∀T,‖X T‖^2=(T:ℝ)*a) (hY:∀T,‖Y T‖^2=(T:ℝ)*b)
    (hXY:∀T,inner ℝ (X T) (Y T)=(T:ℝ)*c)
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
  have hA:∀T:NNReal,0<T→‖A T‖=Real.sqrt a:=by
    intro T ht
    have ht':0<(T:ℝ):=by exact_mod_cast ht
    rw [←Real.sqrt_sq (norm_nonneg (A T))]
    congr 1
    unfold A
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs,hX]
    field_simp
  have hB:∀T:NNReal,0<T→‖B T‖=Real.sqrt b:=by
    intro T ht
    have ht':0<(T:ℝ):=by exact_mod_cast ht
    rw [←Real.sqrt_sq (norm_nonneg (B T))]
    congr 1
    unfold B
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs,hY]
    field_simp
  have hAB:∀T:NNReal,0<T→inner ℝ (A T) (B T)=c:=by
    intro T ht
    have ht':0<(T:ℝ):=by exact_mod_cast ht
    unfold A B
    rw [real_inner_smul_left,real_inner_smul_right,hXY,←mul_assoc,←pow_two,hs]
    field_simp
  have hW:Tendsto (fun T=>‖U T‖*‖V T‖+‖U T‖*Real.sqrt b+Real.sqrt a*‖V T‖) atTop (𝓝 0):=by
    simpa using ((hU.mul hV).add (hU.mul_const (Real.sqrt b))).add (hV.const_mul (Real.sqrt a))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hW.eventually (eventually_lt_nhds hε),eventually_ge_atTop (1:NNReal)] with T ht h1
  have hT:0<T:=zero_lt_one.trans_le h1
  have hPU:s T • P T=U T+A T:=by unfold U A;rw [smul_sub,sub_add_cancel]
  have hQV:s T • Q T=V T+B T:=by unfold V B;rw [smul_sub,sub_add_cancel]
  have H:(T:ℝ)⁻¹*inner ℝ (P T) (Q T)-c=inner ℝ (U T) (V T)+inner ℝ (U T) (B T)+inner ℝ (A T) (V T):=by
    have h1':inner ℝ (s T • P T) (s T • Q T)=(T:ℝ)⁻¹*inner ℝ (P T) (Q T):=by
      rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←pow_two,hs]
    rw [←h1',hPU,hQV,inner_add_left,inner_add_right,inner_add_right,hAB T hT]
    ring
  rw [Real.dist_eq,H]
  have hu:=norm_inner_le_norm (𝕜:=ℝ) (U T) (V T)
  have hv:=norm_inner_le_norm (𝕜:=ℝ) (U T) (B T)
  have hw:=norm_inner_le_norm (𝕜:=ℝ) (A T) (V T)
  simp only [Real.norm_eq_abs] at hu hv hw
  rw [hA T hT] at hw
  rw [hB T hT] at hv
  have hbound:=abs_add_le (inner ℝ (U T) (V T)+inner ℝ (U T) (B T)) (inner ℝ (A T) (V T))
  have hbound2:=abs_add_le (inner ℝ (U T) (V T)) (inner ℝ (U T) (B T))
  linarith
#print axioms actualPalmHilbertCovarianceTransfer
end
end ASEPTwoPin
