import ASEP1DWeakEndpointCylinderApprox
import ASEP1DMarkedCylinderTerminalFourth
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem diffusiveUI_pointwise (x y K:ℝ) (hK:0<K):
    x^2≤2*(x-y)^2+2*y^4/K^2+(1+2*K^2)*min 1 |x|:=by
  have hn:0≤2*y^4/K^2:=by positivity
  have hh:0≤2*(x-y)^2:=by positivity
  by_cases hx:|x|≤1
  · rw [min_eq_right hx]
    have Hx:x^2≤|x|:=by
      rw [←sq_abs x]
      nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    nlinarith [mul_nonneg (show 0≤2*K^2 by positivity) (abs_nonneg x)]
  · rw [min_eq_left (le_of_not_ge hx)]
    have E:x^2≤2*(x-y)^2+2*y^2:=by nlinarith [sq_nonneg (x-2*y)]
    by_cases hy:|y|≤K
    · have H:y^2≤K^2:=by rw [←sq_abs y];exact pow_le_pow_left₀ (abs_nonneg y) hy 2
      nlinarith
    · have hy':K^2≤y^2:=by rw [←sq_abs y];exact pow_le_pow_left₀ hK.le (le_of_not_ge hy) 2
      have H:y^2≤y^4/K^2:=(le_div_iff₀ (sq_pos_of_pos hK)).mpr (by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy')])
      have hh':2*y^2≤2*y^4/K^2:=by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left H (by norm_num)
      exact E.trans (by rw [mul_one];exact (add_le_add_left hh' _).trans (le_add_of_nonneg_right (by positivity)))
theorem diffusiveUI_integral {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Lp ℝ 2 μ) (K:ℝ) (hK:0<K) (hY:Integrable (fun a=>Y a^4) μ):
    ‖X‖^2≤2*‖X-Y‖^2+2*(∫a,Y a^4∂μ)/K^2+(1+2*K^2)*(∫a,min 1 |X a|∂μ):=by
  have hXm:=Lp.memLp X
  have hYm:=Lp.memLp Y
  have hXI:Integrable (fun a=>X a^2) μ:=by simpa only [pow_two] using hXm.integrable_mul hXm
  have hDI:Integrable (fun a=>(X a-Y a)^2) μ:=by
    have h:=hXm.sub hYm
    simpa only [Pi.sub_apply,pow_two] using h.integrable_mul h
  have hClip:Integrable (fun a=>min 1 |X a|) μ:=Integrable.of_bound
    ((continuous_const.min continuous_abs : Continuous (fun x:ℝ=>min 1 |x|)).comp_aestronglyMeasurable hXm.aestronglyMeasurable) 1 (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))];exact min_le_left _ _)
  have hR:(fun a=>2*(X a-Y a)^2+2*Y a^4/K^2+(1+2*K^2)*min 1 |X a|)=
    (fun a=>2*(X a-Y a)^2)+(fun a=>(2/K^2)*Y a^4)+(fun a=>(1+2*K^2)*min 1 |X a|):=by funext a;simp only [Pi.add_apply];ring
  have H:=integral_mono hXI ((hDI.const_mul 2).add (hY.const_mul (2/K^2)) |>.add (hClip.const_mul (1+2*K^2)))
    (fun a=>by rw [←hR];exact diffusiveUI_pointwise (X a) (Y a) K hK)
  have h1:Integrable (fun a=>2*(X a-Y a)^2) μ:=hDI.const_mul 2
  have h2:Integrable (fun a=>(2/K^2)*Y a^4) μ:=hY.const_mul _
  have h3:Integrable (fun a=>(1+2*K^2)*min 1 |X a|) μ:=hClip.const_mul _
  simp only [Pi.add_apply] at H
  have h12:Integrable (fun a=>2*(X a-Y a)^2+(2/K^2)*Y a^4) μ:=h1.add h2
  rw [integral_add h12 h3,integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul] at H
  have hXeq:‖X‖^2=∫a,X a^2∂μ:=by
    rw [←actualPalmRealLpSquareIntegral _ _ hXm,Lp.toLp_coeFn]
  have hDeq:‖X-Y‖^2=∫a,(X a-Y a)^2∂μ:=by
    change ‖X-Y‖^2=∫a,((X:Ω→ℝ)-(Y:Ω→ℝ)) a ^2∂μ
    rw [←actualPalmRealLpSquareIntegral _ _ (hXm.sub hYm),MemLp.toLp_sub hXm hYm,Lp.toLp_coeFn,Lp.toLp_coeFn]
  rw [hXeq,hDeq]
  convert H using 1 <;> ring
#print axioms diffusiveUI_pointwise
#print axioms diffusiveUI_integral
end
end ASEP1D
