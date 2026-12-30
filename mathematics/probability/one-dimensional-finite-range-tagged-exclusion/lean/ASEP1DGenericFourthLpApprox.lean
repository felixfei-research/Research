import ASEP1DGenericUIConvergence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem fourthLp_sumScale {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:Lp ℝ 2 μ) (hX:Integrable (fun a=>X a^4) μ) (hY:Integrable (fun a=>Y a^4) μ) (c:ℝ):
    Integrable (fun a=>(c•(X+Y):Lp ℝ 2 μ) a^4) μ∧
    (∫a,(c•(X+Y):Lp ℝ 2 μ) a^4∂μ)≤8*c^4*((∫a,X a^4∂μ)+(∫a,Y a^4∂μ)):=by
  have hX4:=realMemLp4_of_integrableFourth μ X (Lp.memLp X).aestronglyMeasurable hX
  have hY4:=realMemLp4_of_integrableFourth μ Y (Lp.memLp Y).aestronglyMeasurable hY
  have hS:=asepGenericL4Fourth (X+Y:Ω→ℝ) (hX4.add hY4)
  have he:(fun a=>(c•(X+Y):Lp ℝ 2 μ) a^4)=ᵐ[μ](fun a=>c^4*(X a+Y a)^4):=by
    filter_upwards [Lp.coeFn_smul c (X+Y),Lp.coeFn_add X Y] with a e1 e2
    change (c•(X+Y):Lp ℝ 2 μ) a^4=_
    rw [e1]
    change (c*((X+Y:Lp ℝ 2 μ) a))^4=_
    rw [e2]
    simp only [Pi.add_apply,mul_pow]
  have hSI:Integrable (fun a=>c^4*(X a+Y a)^4) μ:=by simpa only [Pi.add_apply] using hS.const_mul (c^4)
  refine ⟨hSI.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  have H:(∫a,(X a+Y a)^4∂μ)≤8*((∫a,X a^4∂μ)+(∫a,Y a^4∂μ)):=by
    have Hi:Integrable (fun a=>(X a+Y a)^4) μ:=by simpa only [Pi.add_apply] using hS
    have H:=integral_mono Hi ((hX.add hY).const_mul 8) (fun a=>by
      change (X a+Y a)^4≤8*(X a^4+Y a^4)
      apply le_trans (b:=4*((X a)^2+(Y a)^2)^2)
      · have P:(X a+Y a)^2≤2*((X a)^2+(Y a)^2):=by nlinarith [sq_nonneg (X a-Y a)]
        have Q:=pow_le_pow_left₀ (sq_nonneg (X a+Y a)) P 2
        nlinarith only [Q]
      · nlinarith [sq_nonneg ((X a)^2-(Y a)^2)])
    simp only [Pi.add_apply] at H
    have hXY:Integrable (fun a=>X a^4+Y a^4) μ:=hX.add hY
    rwa [integral_const_mul,integral_add hX hY] at H
  exact (mul_le_mul_of_nonneg_left H (by positivity:c^4≥0)).trans (by ring_nf;exact le_rfl)
#print axioms fourthLp_sumScale
end
end ASEP1D
