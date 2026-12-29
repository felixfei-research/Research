import ASEPActualPalmBallisticClosedGraphAZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticDegreeZFullExact (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u=
      ∫⁻ z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)):=by
  intro inv g d Ψ
  unfold actualDegreeBallisticZ
  have hg:∀z:UnitTorus2,(w*|d z|^(1+α)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z)))^2=
      (d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z):=by
    intro z
    have hE:0≤actualReferenceFiberAuxEnergy n lam t (g z):=by unfold actualReferenceFiberAuxEnergy;positivity
    have hx:|d z|^(1+α)=|d z| * |d z|^α:=by
      by_cases h:d z=0
      · rw [h,abs_zero,Real.zero_rpow (by linarith:1+α≠0),zero_mul]
      · rw [Real.rpow_add (abs_pos.mpr h),Real.rpow_one]
    rw [hx,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hE,sq_abs]
    unfold Ψ
    ring
  change (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤8},ENNReal.ofReal ((w*|d z|^(1+α)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z)))^2))=_
  simp_rw [hg]
  have he:{z:UnitTorus2|physicalMomentumRadius z≤8}=Set.univ:=Set.eq_univ_of_forall actualPhysicalRadius_le_eight
  rw [he,Measure.restrict_univ]

#print axioms actualBallisticDegreeZFullExact
end
end ASEPTwoPin
