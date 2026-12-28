import ASEPActualTaggedShiftCommutatorGlobal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualDegreeFamilyMassDisintegration (V:ℕ→Finset Site→ℂ):
    (∑'n,homogeneousSqMass n (V n))=∑' B:Finset Site,ENNReal.ofReal (‖V B.card B‖^2):=by
  rw [←actualHomogeneousMassDisintegration]
  apply tsum_congr
  intro n
  unfold homogeneousSqMass
  apply tsum_congr
  intro B
  split_ifs with h
  · subst n;rfl
  · rfl

theorem actualVacancyDegreeMassContract (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (V:ℕ→Finset Site→ℂ):
    (∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a V n))≤∑'n,homogeneousSqMass n (V n):=by
  rw [actualVacancyOutputMassDisintegration,actualDegreeFamilyMassDisintegration]
  exact actualVacancyGlobalMassContraction ρ hρ hρ1 a (fun B=>V B.card B)

#print axioms actualVacancyDegreeMassContract
end
end ASEPTwoPin
