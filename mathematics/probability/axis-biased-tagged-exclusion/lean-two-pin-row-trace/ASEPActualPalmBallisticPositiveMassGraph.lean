import ASEPActualPalmBallisticInverseAuxMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticFullZPositiveMassBound (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    (∫⁻ z:UnitTorus2,ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z)))≤
       ENNReal.ofReal ((actualBallisticDriftBound ρ v)^2*(w*(actualBallisticDriftBound ρ v)^α)^2)*
       ENNReal.ofReal (lam⁻¹*‖u‖^2):=by
  intro inv g d Ψ
  let s:=actualBallisticDriftBound ρ v
  let C:=s^2*(w*s^α)^2
  have hC:0≤C:=by unfold C;positivity
  have hs:0<s:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM:(∫⁻z:UnitTorus2,ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t (g z)))≤ENNReal.ofReal (lam⁻¹*‖u‖^2):=
    actualReferenceInverseAuxIntegralBound n hn lam t hlam ht u hu
  apply le_trans _ (mul_le_mul_left' hM (ENNReal.ofReal C))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro z
  change ENNReal.ofReal ((d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z))≤ENNReal.ofReal C*ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam t (g z))
  rw [←ENNReal.ofReal_mul hC]
  have hd:|d z|≤s:=(actualReferenceDriftSpeedBound ρ v z).trans (le_max_right _ _)
  have hds:(d z)^2≤s^2:=by rw [←sq_abs (d z)];exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hP:(Ψ z)^2≤(w*s^α)^2:=by
    unfold Ψ;rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_le_rpow (abs_nonneg _) hd hα) _) (sq_nonneg _)
  have hE:0≤actualReferenceFiberAuxEnergy n lam t (g z):=by unfold actualReferenceFiberAuxEnergy;positivity
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul hds hP (sq_nonneg _) (sq_nonneg _)) hE)

theorem actualBallisticDegreeZLeFull (n:ℕ) (hn:0<n) (lam t w α ρ δ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    actualDegreeBallisticZ n hn lam t w α ρ δ hlam ht v u≤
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
  change (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤δ},ENNReal.ofReal ((w*|d z|^(1+α)*Real.sqrt (actualReferenceFiberAuxEnergy n lam t (g z)))^2))≤_
  simp_rw [hg]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

#print axioms actualBallisticFullZPositiveMassBound
#print axioms actualBallisticDegreeZLeFull
end
end ASEPTwoPin
