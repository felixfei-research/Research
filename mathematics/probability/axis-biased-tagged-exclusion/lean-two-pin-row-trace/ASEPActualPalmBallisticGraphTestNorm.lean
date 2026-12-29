import ASEPActualPalmBallisticGlobalTestPairing
import ASEPActualPalmBallisticAuxIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticTestCloudGraphEnergyBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ENNReal.ofReal lam*homogeneousSqMass n H+ENNReal.ofReal (t/4)*complexExchangeEnergy n H≤
      ENNReal.ofReal ((w*(actualBallisticDriftBound ρ v)^α)^2)*
        (∫⁻ z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z))):=by
  intro H inv g d Ψ
  let C:ℝ:=(w*(actualBallisticDriftBound ρ v)^α)^2
  have hC:0≤C:=sq_nonneg _
  have ht0:0≤t:=by linarith
  rw [←actualReferenceFiberAuxEnergyIntegral n hn lam t hlam.le ht0 H]
  rw [←lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [actualBallisticTestCloudAuxEnergy n hn lam t w α ρ hlam ht hα v u] with z hz
  change ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t (actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z))≤_
  rw [hz,←ENNReal.ofReal_mul hC]
  have hd:|d z|≤actualBallisticDriftBound ρ v:=(actualReferenceDriftSpeedBound ρ v z).trans (le_max_right _ _)
  have hp:|d z|^α≤(actualBallisticDriftBound ρ v)^α:=Real.rpow_le_rpow (abs_nonneg _) hd hα
  have hΨ:(Ψ z)^2≤C:=by
    unfold Ψ C
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hp _) (sq_nonneg _)
  have hnneg:0≤(d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z):=by unfold actualReferenceFiberAuxEnergy;positivity
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΨ hnneg)

#print axioms actualBallisticTestCloudGraphEnergyBound
end
end ASEPTwoPin
