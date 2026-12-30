import ASEP1DRankMartingaleL4
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem genericFourthMartingale_step {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ] (X Y:Ω→ℝ)
    (hX:@StronglyMeasurable Ω ℝ _ m₀ X) (hXL:MemLp X 4 μ) (hYL:MemLp Y 4 μ)
    (hZero:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,Y a∂μ=0)
    (C:ℝ) (hC:0≤C)
    (hSq:(∫a,X a^2*Y a^2∂μ)≤C*(∫a,X a^2∂μ)):
    (∫a,(X a+Y a)^4∂μ)≤(∫a,X a^4∂μ)+8*C*(∫a,X a^2∂μ)+3*(∫a,Y a^4∂μ):=by
  letI:MeasurableSpace Ω:=m
  have hX4:=asepGenericL4Fourth X hXL
  have hY4:=asepGenericL4Fourth Y hYL
  have hP:=asepGenericL4FourthProduct X Y hXL hYL
  have hXY:Integrable (fun a=>X a^2*Y a^2) μ:= (asepGenericL4Square X hXL).integrable_mul (asepGenericL4Square Y hYL)
  have hS:=asepGenericL4Fourth (X+Y) (hXL.add hYL)
  have hZ:=actualPalmIntegrablePastMultiplierZero hm μ Y (hYL.integrable (by norm_num)) hZero (fun a=>X a^3) (hX.pow 3) hP
  have H: (∫a,(X a+Y a)^4∂μ)≤∫a,X a^4+4*(X a^3*Y a)+8*(X a^2*Y a^2)+3*Y a^4∂μ:=by
    apply integral_mono hS (((hX4.add (hP.const_mul _)).add (hXY.const_mul _)).add (hY4.const_mul _))
    intro a
    have H:=sq_nonneg (X a*Y a-Y a^2)
    change (X a+Y a)^4≤X a^4+4*(X a^3*Y a)+8*(X a^2*Y a^2)+3*Y a^4
    nlinarith only [H]
  have hA:Integrable (fun a=>X a^4+4*(X a^3*Y a)) μ:=hX4.add (hP.const_mul _)
  have hB:Integrable (fun a=>X a^4+4*(X a^3*Y a)+8*(X a^2*Y a^2)) μ:=hA.add (hXY.const_mul _)
  rw [integral_add hB (hY4.const_mul _),integral_add hA (hXY.const_mul _),integral_add hX4 (hP.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,hZ,mul_zero,add_zero] at H
  exact H.trans (by linarith)
#print axioms genericFourthMartingale_step
end
end ASEP1D
