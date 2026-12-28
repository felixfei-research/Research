import ASEPActualVacancyTrueEnergyClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyPinSliceMass (m:ℕ) (a:Site) (g:Finset Site→ℂ):
    homogeneousSqMass m (pinSlice a g)≤homogeneousSqMass (m+1) g:=by
  classical
  unfold homogeneousSqMass
  let f:=fun B:Finset Site=>if B.card=m then ENNReal.ofReal (‖pinSlice a g B‖^2) else 0
  have hs:Function.support f⊆{B:Finset Site|a∉B}:=by
    intro B hB
    by_contra he
    have ha:a∈B:=by simpa using he
    exact hB (by simp [f,pinSlice,ha])
  change (∑'B,f B)≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away a) _)
  apply ENNReal.tsum_le_tsum
  intro B
  have ha:a∉B.val:=B.property
  unfold f pinSlice
  rw [if_neg ha,Finset.card_insert_of_notMem ha]
  by_cases h:B.val.card=m
  · simp [h]
  · simp [h]

#print axioms actualVacancyPinSliceMass
end
end ASEPTwoPin
