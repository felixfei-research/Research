import ASEP1DVacancyFrontReflection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def leftVacancyFrontGoodSet (Q K R:ℕ):Set (ℤ→Bool):={η|solidNeighborhood Q η∧leftVacancyFrontClipped R η<(K:ℝ)}
theorem leftVacancyFrontGoodSet_measurable (Q K R:ℕ):MeasurableSet (leftVacancyFrontGoodSet Q K R):=
  (solidNeighborhood_measurable Q).inter ((leftVacancyFrontClipped_measurable R) measurableSet_Iio)
theorem leftVacancyFrontGoodSet_support (Q K R:ℕ) (hQR:Q≤R):orderPhysicalSupport (R:ℤ) ((leftVacancyFrontGoodSet Q K R).indicator (fun _=>(1:ℝ))):=by
  intro η ξ h
  have hS:solidNeighborhood Q η↔solidNeighborhood Q ξ:=by
    unfold solidNeighborhood
    constructor <;> intro H x hx
    · rw [←h x (hx.trans (by exact_mod_cast hQR))];exact H x hx
    · rw [h x (hx.trans (by exact_mod_cast hQR))];exact H x hx
  have hF:=leftVacancyFrontClipped_support R η ξ h
  have hG:η∈leftVacancyFrontGoodSet Q K R↔ξ∈leftVacancyFrontGoodSet Q K R:=by unfold leftVacancyFrontGoodSet;rw [Set.mem_setOf_eq,Set.mem_setOf_eq,hS,hF]
  simp only [Set.indicator_apply,hG]
#print axioms leftVacancyFrontGoodSet_measurable
#print axioms leftVacancyFrontGoodSet_support
end
end ASEP1D
