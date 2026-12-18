import GibbsMultisite
open scoped ENNReal
open Set Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary
theorem actual_stationary_summable_pair_multisite_DLR (F : Ultrafilter ℕ) (hF : (F:Filter ℕ)≤atTop)
    (a : ℕ→ℝ) (ha0 : a 0=0) (ha : Summable (fun r=>|a r|)) :
    ∃ (ν : Measure Configuration) (hν : IsProbabilityMeasure ν), MeasurePreserving shift ν ν ∧
      ∀ S : Finset ℤ, ∀ᵐ w ∂(ν.map (blockOutside S)), ∀ c : Word S,
        letI := hν
        (blockConditional S ν w {c}).toReal =
          blockBoltzmann a S (joinBlock S (w,fun _=>false)) c := by
  obtain ⟨ν,hν,hs,h⟩ := actual_summable_pair_stationary_specification F hF a ha0 ha
  letI := hν
  exact ⟨ν,hν,hs,fun S=>actual_multisite_DLR_conditional a ha ha0 ν S h⟩
#print axioms actual_stationary_summable_pair_multisite_DLR
end GibbsFit.Binary

