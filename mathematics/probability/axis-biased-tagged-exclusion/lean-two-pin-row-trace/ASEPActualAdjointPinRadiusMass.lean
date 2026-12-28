import ASEPActualAdjointPhysicalDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPinSliceVec (a:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):FiberPairLp:=
  ⟨pinSlice a g,memℓp_gen (by simpa using pinSlice_l2 g a hg)⟩

def actualRadiusWeight (α:ℝ) (hα:0≤α):C(UnitTorus2,ℂ):=
  ⟨fun z=>↑((physicalMomentumRadius z)^α),
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hα).comp physicalMomentumRadius_continuous)⟩

theorem actualRadiusWeight_sq (α:ℝ) (hα:0≤α) (z:UnitTorus2):
    ‖actualRadiusWeight α hα z‖^2=(physicalMomentumRadius z)^(2*α):=by
  change ‖(↑((physicalMomentumRadius z)^α):ℂ)‖^2=_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,←Real.rpow_natCast _ 2,←Real.rpow_mul (show 0≤physicalMomentumRadius z from Real.sqrt_nonneg _)]
  ring_nf

theorem actualPinRadiusMassPhysical (n:ℕ) (hn:0<n) (α:ℝ) (hα:0<α) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy (n+1) g≠⊤):
    let u:=actualPinSliceVec a g hg
    (∫⁻ z:UnitTorus2,ENNReal.ofReal ((physicalMomentumRadius z)^(2*α))*
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z))≤
        ENNReal.ofReal (adjointRadiusConstant α (n+1))*
        ((n+1:ℕ)*16*((36000*((n+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (n+1) g)):=by
  intro u
  have he:=actualFreeWeightedMassExact n hn (pinSlice a g) (pinSlice_l2 g a hg) (actualRadiusWeight α hα.le)
  simp_rw [actualRadiusWeight_sq] at he
  change _=(∫⁻ z:UnitTorus2,ENNReal.ofReal ((physicalMomentumRadius z)^(2*α))*
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)) at he
  rw [←he]
  exact actualAdjointWeightedPinRadius n α hα a g hg hE

#print axioms actualPinRadiusMassPhysical
end
end ASEPTwoPin
