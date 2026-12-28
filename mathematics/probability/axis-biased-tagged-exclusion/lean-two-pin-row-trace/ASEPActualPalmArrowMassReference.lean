import ASEPActualPalmOccupiedProjectionMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderLpMassENNReal (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (‖actualPalmCylinderLp V g hg‖^2)=∑'B:Finset Site,ENNReal.ofReal (‖g B‖^2):=by
  rw [actualPalmCylinderLpNormSq]
  unfold actualCylinderCoefficientNormSq
  rw [tsum_eq_sum (s:=V.powerset) (fun B hB=>by rw [hg B (fun h=>hB (Finset.mem_powerset.mpr h)),norm_zero];norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  symm
  apply tsum_eq_sum
  intro B hB
  rw [hg B (fun h=>hB (Finset.mem_powerset.mpr h)),norm_zero];norm_num

theorem actualPalmBulkArrowMassUpper (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (V:Finset Site) (z x:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)‖^2)≤
      if x=0 ∨ x= -z then 0 else ∑'n:ℕ,actualBondEnergy n g (squeezeSite x) (squeezeSite (x+z)):=by
  rw [actualPalmCylinderLpMassENNReal]
  unfold actualPalmBulkSiteOperator
  split_ifs
  · simp
  · let d:=fun B=>actualCloudPermutation (Equiv.swap (squeezeSite x) (squeezeSite (x+z))) g B-g B
    unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock
    change (∑'B:Finset Site,ENNReal.ofReal (‖actualOccupiedBlock ρ (squeezeSite x) (actualVacancyBlock ρ (squeezeSite (x+z)) d) B‖^2))≤_
    apply (actualOccupiedGlobalMassContraction ρ hρ hρ1 _ _).trans
    apply (actualVacancyGlobalMassContraction ρ hρ hρ1 _ _).trans
    rw [actualPalmBondSumCloudDisintegration]
    rfl

theorem actualPalmTagArrowMassExact (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (‖actualPalmCylinderLp _ _ (actualPalmTaggedMarkOperatorSupport ρ V j g hG)‖^2)=
      actualPalmTaggedVacancyEnergy ρ (squeezeSite (actualPalmDirection j)) j (actualCloudDegreeRestriction g):=by
  rw [actualPalmCylinderLpMassENNReal]
  unfold actualPalmTaggedMarkOperator actualPalmTaggedVacancyEnergy
  rw [actualPalmFullTagDegreeRestriction]
  
#print axioms actualPalmCylinderLpMassENNReal
#print axioms actualPalmBulkArrowMassUpper
#print axioms actualPalmTagArrowMassExact
end
end ASEPTwoPin
