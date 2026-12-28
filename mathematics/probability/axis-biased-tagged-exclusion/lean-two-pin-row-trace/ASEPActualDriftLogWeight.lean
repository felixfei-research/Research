import ASEPActualFreeWeightedMassExact
import ASEPActualReferencePhysicalBallisticIntegrated
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def driftLogTrunc (n j:ℕ) (ρ:ℝ) (v:Fin 2→ℝ):C(UnitTorus2,ℂ):=
  ⟨fun z=>↑(actualReferenceFiberDrift ρ v z * Real.log (2+((n+1:ℕ):ℝ)/max (1/(j+1:ℝ)) (physicalMomentumRadius z))),
    by
      apply Complex.continuous_ofReal.comp
      apply (actualReferenceFiberDrift_continuous ρ v).mul
      have hp (z:UnitTorus2):0<max (1/(j+1:ℝ)) (physicalMomentumRadius z):=
        lt_of_lt_of_le (by positivity) (le_max_left _ _)
      apply (continuous_const.add (continuous_const.div (continuous_const.max physicalMomentumRadius_continuous)
        (fun z=>ne_of_gt (hp z)))).log
      intro z
      change 2+((n+1:ℕ):ℝ)/max (1/(j+1:ℝ)) (physicalMomentumRadius z) ≠ 0
      have := div_nonneg (by positivity:0≤((n+1:ℕ):ℝ)) (hp z).le
      linarith⟩

theorem driftLogTrunc_sq (n j:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    ‖driftLogTrunc n j ρ v z‖^2=(actualReferenceFiberDrift ρ v z)^2 *
      (Real.log (2+((n+1:ℕ):ℝ)/max (1/(j+1:ℝ)) (physicalMomentumRadius z)))^2:=by
  change ‖(↑(actualReferenceFiberDrift ρ v z * _):ℂ)‖^2=_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

theorem driftLogTrunc_mono (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    Monotone (fun j:ℕ=>ENNReal.ofReal (‖driftLogTrunc n j ρ v z‖^2)):=by
  intro j k hjk
  have hd:1/(k+1:ℝ)≤1/(j+1:ℝ):=by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hjk
  have hmax:=max_le_max hd (le_refl (physicalMomentumRadius z))
  have hp (i:ℕ):0<max (1/(i+1:ℝ)) (physicalMomentumRadius z):=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlog (i:ℕ):0≤Real.log (2+((n+1:ℕ):ℝ)/max (1/(i+1:ℝ)) (physicalMomentumRadius z)):=by
    apply Real.log_nonneg
    have := div_nonneg (by positivity:0≤((n+1:ℕ):ℝ)) (hp i).le
    linarith
  apply ENNReal.ofReal_le_ofReal
  rw [driftLogTrunc_sq,driftLogTrunc_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (sq_le_sq₀ (hlog j) (hlog k)).2
  apply Real.log_le_log
  · have := div_nonneg (by positivity:0≤((n+1:ℕ):ℝ)) (hp j).le
    linarith
  · gcongr

theorem driftLogTrunc_iSup (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):
    (⨆ j:ℕ,ENNReal.ofReal (‖driftLogTrunc n j ρ v z‖^2))=
      ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2):=by
  by_cases hz:physicalMomentumRadius z=0
  · have hd:actualReferenceFiberDrift ρ v z=0:=by
      have h:=actualReferenceFiberDrift_radius ρ v z
      rw [hz,mul_zero] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    simp [driftLogTrunc_sq,hd]
  · have hp:0<physicalMomentumRadius z:=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    obtain ⟨j,hj⟩:=exists_nat_gt (1/physicalMomentumRadius z)
    have hr:1/(j+1:ℝ)≤physicalMomentumRadius z:=by
      apply (one_div_le (by positivity) hp).2
      linarith
    have he:ENNReal.ofReal (‖driftLogTrunc n j ρ v z‖^2)=
        ENNReal.ofReal ((actualReferenceFiberDrift ρ v z)^2*
        (Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z))^2):=by
      rw [driftLogTrunc_sq,max_eq_right hr]
    apply le_antisymm _ (he ▸ le_iSup (fun k=>ENNReal.ofReal (‖driftLogTrunc n k ρ v z‖^2)) j)
    apply iSup_le
    intro k
    have horder:=driftLogTrunc_mono n ρ v z (show k≤max k j from le_max_left _ _)
    apply horder.trans
    have hh:1/((max k j:ℕ)+1:ℝ)≤1/(j+1:ℝ):=by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ (le_max_right k j)
    dsimp only
    rw [driftLogTrunc_sq,max_eq_right (hh.trans hr)]

#print axioms driftLogTrunc_iSup
#print axioms driftLogTrunc_mono
end
end ASEPTwoPin
