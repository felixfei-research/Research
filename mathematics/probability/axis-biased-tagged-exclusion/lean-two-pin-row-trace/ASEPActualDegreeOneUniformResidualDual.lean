import ASEPActualDegreeOneOrderTwoDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeOneUniformAxisContinuous (ρ p q:ℝ):Continuous (actualDegreeOneUniformAxisSymbol ρ p q):=by
  unfold actualDegreeOneUniformAxisSymbol
  apply Continuous.add
  · exact continuous_const.mul ((continuous_const.mul ((fourier (-1):C(UnitAddCircle,ℂ)).continuous.sub continuous_const)).add ((fourier 1:C(UnitAddCircle,ℂ)).continuous.sub continuous_const))
  · exact continuous_const.mul ((continuous_const.mul ((fourier 1:C(UnitAddCircle,ℂ)).continuous.sub continuous_const)).add ((fourier (-1):C(UnitAddCircle,ℂ)).continuous.sub continuous_const))

def actualDegreeOneUniformResidualSymbol (ρ:ℝ) (p:Fin 4→ℝ):C(UnitTorus2,ℂ):=
  ⟨fun z=>actualDegreeOneUniformAxisSymbol ρ (p 0) (p 1) (z 0)+actualDegreeOneUniformAxisSymbol ρ (p 2) (p 3) (z 1)-
    actualDegreeOneReferenceSymbol ρ (actualPalmTaggedVelocity p) z,
    by
      have h0:Continuous (fun z:UnitTorus2=>actualDegreeOneUniformAxisSymbol ρ (p 0) (p 1) (z 0)):=(actualDegreeOneUniformAxisContinuous ρ (p 0) (p 1)).comp (continuous_apply (0:Fin 2))
      have h1:Continuous (fun z:UnitTorus2=>actualDegreeOneUniformAxisSymbol ρ (p 2) (p 3) (z 1)):=(actualDegreeOneUniformAxisContinuous ρ (p 2) (p 3)).comp (continuous_apply (1:Fin 2))
      exact (h0.add h1).sub (actualDegreeOneReferenceSymbol ρ (actualPalmTaggedVelocity p)).continuous⟩

def actualDegreeOneUniformResidualConstant (ρ:ℝ) (p:Fin 4→ℝ):ℝ:=
  |2-(2-ρ)*(p 0+p 1)|+|2-(2-ρ)*(p 2+p 3)|

theorem actualDegreeOneUniformResidualSymbolBound (ρ:ℝ) (p:Fin 4→ℝ) (z:UnitTorus2):
    ‖actualDegreeOneUniformResidualSymbol ρ p z‖≤actualDegreeOneUniformResidualConstant ρ p*scalarTorusSymbol z:=by
  let a:=2-(2-ρ)*(p 0+p 1)
  let b:=2-(2-ρ)*(p 2+p 3)
  let x:=1-Real.cos (actualPrincipalCoord (z 0))
  let y:=1-Real.cos (actualPrincipalCoord (z 1))
  have hx:0≤x:=sub_nonneg.mpr (Real.cos_le_one _)
  have hy:0≤y:=sub_nonneg.mpr (Real.cos_le_one _)
  have he:scalarTorusSymbol z=2*x+2*y:=actualSymbol_principal z
  have h:actualDegreeOneUniformResidualSymbol ρ p z=((a*x+b*y:ℝ):ℂ):=by
    change actualDegreeOneUniformAxisSymbol ρ (p 0) (p 1) (z 0)+actualDegreeOneUniformAxisSymbol ρ (p 2) (p 3) (z 1)-actualDegreeOneReferenceSymbol ρ (actualPalmTaggedVelocity p) z=_
    rw [actualDegreeOneUniformSkewSymbol]
    change -(((2-ρ)*((p 0+p 1)*x+(p 2+p 3)*y):ℝ):ℂ)+Complex.I*(actualReferenceFiberDrift ρ (actualPalmTaggedVelocity p) z:ℂ)-(-(scalarTorusSymbol z:ℂ)+Complex.I*(actualReferenceFiberDrift ρ (actualPalmTaggedVelocity p) z:ℂ))=_
    rw [he]
    dsimp [a,b]
    push_cast
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,he]
  change |a*x+b*y|≤(|a|+|b|) *(2*x+2*y)
  calc
    _≤|a*x|+|b*y|:=abs_add_le _ _
    _=|a| * x+|b| * y:=by rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
    _≤_:=by nlinarith [mul_nonneg (abs_nonneg a) hx,mul_nonneg (abs_nonneg a) hy,mul_nonneg (abs_nonneg b) hx,mul_nonneg (abs_nonneg b) hy]

theorem actualDegreeOneUniformResidualDual (ρ:ℝ) (p:Fin 4→ℝ) (u v:JointOrbitSeq):
    ENNReal.ofReal (‖inner ℂ v (orbitWeightedSeqCLM u (actualDegreeOneUniformResidualSymbol ρ p))‖)≤
      ENNReal.ofReal (actualDegreeOneUniformResidualConstant ρ p)*
        (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u))^(1/2:ℝ)*
        (complexExchangeEnergy 1 (actualDegreeOneCloudCoeff v))^(1/2:ℝ):=by
  have hc:0≤actualDegreeOneUniformResidualConstant ρ p:=add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply (actualDegreeOneOrderTwoDual _ _ hc (actualDegreeOneUniformResidualSymbolBound ρ p) u v).trans
  rw [actualDegreeOneReferenceFourierExact,actualDegreeOneReferenceFourierExact]
  apply mul_le_mul'
  · apply mul_le_mul_left'
    apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    exact le_mul_of_one_le_left' (by norm_num)
  · apply ENNReal.rpow_le_rpow _ (by norm_num:0≤(1/2:ℝ))
    exact le_mul_of_one_le_left' (by norm_num)

#print axioms actualDegreeOneUniformResidualSymbolBound
#print axioms actualDegreeOneUniformResidualDual
end
end ASEPTwoPin
