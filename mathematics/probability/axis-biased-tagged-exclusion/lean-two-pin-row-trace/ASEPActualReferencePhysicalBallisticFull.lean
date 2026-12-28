import ASEPActualReferencePhysicalBallisticHigh
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1200000

theorem actualReferencePhysicalBallisticIntegratedHigh (n:ℕ) (hn:0<n) (ρ δ:ℝ) (hδ:0<δ) (v:Fin 2→ℝ) (u:FiberPairLp):
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let x:=fun z=>|actualReferenceFiberDrift ρ v z|
    let ell:=fun z=>Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
    (∫⁻ z:UnitTorus2 in {z|δ<physicalMomentumRadius z},ENNReal.ofReal ((x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal))≤
      ENNReal.ofReal ((Real.pi^2/2)*(n:ℝ)*(|ρ| *(∑j:Fin 2,|v j|))^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2)*
      complexExchangeEnergy n u:=by
  intro f x ell
  let S:Set UnitTorus2:={z|δ<physicalMomentumRadius z}
  let K:=(Real.pi^2/2)*(n:ℝ)*(|ρ| * (∑j:Fin 2,|v j|))^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2
  have hK:0≤K:=by unfold K;positivity
  have hS:MeasurableSet S:=measurableSet_lt measurable_const physicalMomentumRadius_continuous.measurable
  have hs:∀ᵐ z:UnitTorus2 ∂volume.restrict S,δ<physicalMomentumRadius z:=ae_restrict_mem hS
  have hb:=ae_restrict_of_ae (s:=S) (actualReferencePhysicalBallisticHigh n hn ρ δ hδ v u)
  have hf:=ae_restrict_of_ae (s:=S) (actualReferenceSpectrum_finite n hn u)
  have hh:∀ᵐ z:UnitTorus2 ∂volume.restrict S,ENNReal.ofReal ((x z)^2*(ell z)^2*(actualFiberMass n (f z)).toReal)≤
      ENNReal.ofReal K*actualFiberEnergy n (f z):=by
    filter_upwards [hs,hb,hf] with z hz hB hf
    rw [←ENNReal.ofReal_toReal hf.2,←ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hB hz.le)
  apply (lintegral_mono_ae hh).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_left'
  rw [←actualReferenceEnergyDirectIntegral n hn u (actualReferenceVecL2 u)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

#print axioms actualReferencePhysicalBallisticIntegratedHigh
end
end ASEPTwoPin
