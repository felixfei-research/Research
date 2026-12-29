import ASEPActualPalmBallisticBulkLogWeight
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticTestFiberEnergyPointBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    ∀ᵐ z:UnitTorus2 ∂volume,
      actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z)≤
      ENNReal.ofReal (4*(Ψ z)^2)*ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)):=by
  intro H inv g d Ψ
  filter_upwards [actualBallisticTestCloudAuxEnergy n hn lam t w α ρ hlam ht hα v u,actualReferenceSpectrum_finite n hn H] with z hAux hFin
  let F:=actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z
  let E:=actualFiberEnergy n F
  have hE:E≠⊤:=hFin.2
  have h0:(1/4:ℝ)*E.toReal≤actualReferenceFiberAuxEnergy n lam t F:=by
    unfold actualReferenceFiberAuxEnergy
    have h:=mul_le_mul_of_nonneg_right (show (1/4:ℝ)≤t/4 by linarith) (ENNReal.toReal_nonneg (a:=E))
    change (1/4:ℝ)*E.toReal≤lam*(actualFiberMass n F).toReal+t/4*E.toReal
    linarith only [h, mul_nonneg hlam.le (ENNReal.toReal_nonneg (a:=actualFiberMass n F))]
  change actualReferenceFiberAuxEnergy n lam t F=(Ψ z)^2*((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)) at hAux
  rw [hAux] at h0
  change E≤_
  rw [←ENNReal.ofReal_toReal hE,←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h0])

#print axioms actualBallisticTestFiberEnergyPointBound
end
end ASEPTwoPin
