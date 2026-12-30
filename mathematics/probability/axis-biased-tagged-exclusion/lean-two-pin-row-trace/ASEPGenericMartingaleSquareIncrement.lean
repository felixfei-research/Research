import ASEPGenericMartingaleTriangularCharacteristic
import ASEPActualPalmPastL2MultiplierOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericMartingaleSquareIncrement {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ] (X Y U V:Ω→ℝ)
    (hX:MemLp X 2 μ) (hY:MemLp Y 2 μ) (hU:Integrable U μ) (hV:Integrable V μ)
    (hXa:@StronglyMeasurable Ω ℝ _ m₀ X)
    (hM:∀A:Set Ω,@MeasurableSet Ω m₀ A→∫a in A,Y a-X a ∂μ=0)
    (hB:∀A:Set Ω,@MeasurableSet Ω m₀ A→∫a in A,(Y a)^2-V a-((X a)^2-U a) ∂μ=0)
    (A:Set Ω) (hA:@MeasurableSet Ω m₀ A):
    (∫a in A,(Y a-X a)^2-(V a-U a) ∂μ)=0:=by
  letI:MeasurableSpace Ω:=m
  have hXm:MeasurableSet A:=hm A hA
  have hD:MemLp (fun a=>Y a-X a) 2 μ:=hY.sub hX
  have hD1:Integrable (fun a=>Y a-X a) μ:=hD.integrable (by norm_num)
  have hCross:Integrable (fun a=>X a*(Y a-X a)) μ:=hX.integrable_mul hD
  have hzero:(∫a in A,X a*(Y a-X a) ∂μ)=0:=by
    apply actualPalmIntegrablePastMultiplierZero hm (μ.restrict A) _ hD1.integrableOn _ X hXa hCross.integrableOn
    intro B hB'
    rw [Measure.restrict_restrict (hm B hB')]
    exact hM (B∩A) (hB'.inter hA)
  have hX2:Integrable (fun a=>(X a)^2) μ:= (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hY2:Integrable (fun a=>(Y a)^2) μ:= (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  have hEq:(fun a=>(Y a-X a)^2-(V a-U a))=(fun a=>(Y a)^2-V a-((X a)^2-U a)-2*(X a*(Y a-X a))):=by funext a;ring
  have h1:Integrable (fun a=>(Y a)^2-V a-((X a)^2-U a)) μ:=(hY2.sub hV).sub (hX2.sub hU)
  have h2:Integrable (fun a=>2*(X a*(Y a-X a))) μ:=hCross.const_mul 2
  rw [hEq,integral_sub h1.integrableOn h2.integrableOn,hB A hA,integral_const_mul,hzero,mul_zero,sub_zero]

#print axioms asepGenericMartingaleSquareIncrement
end
end ASEPTwoPin
