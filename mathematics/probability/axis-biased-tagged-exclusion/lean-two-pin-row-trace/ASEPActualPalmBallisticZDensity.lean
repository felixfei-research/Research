import ASEPActualPalmBallisticIntegralPairCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualBallisticZDensity (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (z:UnitTorus2):ℝ≥0∞:=
  let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  let d:=actualReferenceFiberDrift ρ v z
  ENNReal.ofReal (d^2*(w*|d|^α)^2*actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z))

theorem actualBallisticZDensity_measurable (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    AEMeasurable (actualBallisticZDensity n hn lam t w α ρ hlam ht v u) volume:=by
  let U:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  let g:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z
  let d:=actualReferenceFiberDrift ρ v
  have hg:AEMeasurable (fun z=>actualReferenceFiberAuxEnergy n lam t (g z)) volume:=by
    unfold g actualReferenceFiberAuxEnergy
    exact (aemeasurable_const.mul (actualReferenceFiberMass_measurable n hn U (actualReferenceVecL2 U)).ennreal_toReal).add
      (aemeasurable_const.mul (actualReferenceFiberEnergy_measurable n hn U (actualReferenceVecL2 U)).ennreal_toReal)
  have hd:Measurable (fun z:UnitTorus2=>d z):=(actualReferenceFiberDrift_continuous ρ v).measurable
  have hda:Measurable (fun z:UnitTorus2=>|d z|):=by simpa only [Real.norm_eq_abs] using hd.norm
  exact (((hd.pow_const 2).aemeasurable.mul ((measurable_const.mul (hda.pow_const α)).pow_const 2).aemeasurable).mul hg).ennreal_ofReal

theorem actualBallisticZDensity_integral (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    (∫⁻z:UnitTorus2,actualBallisticZDensity n hn lam t w α ρ hlam ht v u z)=actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u:=
  (actualBallisticDegreeZFullExact n hn lam t w α ρ hlam ht hα v u).symm

#print axioms actualBallisticZDensity_measurable
#print axioms actualBallisticZDensity_integral
end
end ASEPTwoPin
