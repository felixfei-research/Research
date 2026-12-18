import GibbsInfiniteComparison
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory
namespace GibbsFit.Binary

theorem actual_small_pair_heatBath_uniqueness (a : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (hθ : 2*(∑' r,|a r|)<1) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ j,pairHeatBathLaw a j μ=μ) (hν : ∀ j,pairHeatBathLaw a j ν=ν) :
    μ=ν := by
  obtain ⟨γ,hγ,hc,hb⟩ := actual_infinite_Dobrushin_coupling a a ha ha hθ μ ν hμ hν
  letI := hγ
  have he (j : ℤ) : ∀ᵐ x : SpinPair ∂γ, x.1 j=x.2 j := by
    have h0 : (∫ x,siteMismatch j x ∂γ)=0 := le_antisymm
      (by simpa [mismatchExpectation] using hb j) (integral_nonneg (siteMismatch_nonneg j))
    have hh := (integral_eq_zero_iff_of_nonneg (siteMismatch_nonneg j)
      (siteMismatch_integrable γ j)).mp h0
    filter_upwards [hh] with x hx
    by_contra hne
    simpa [siteMismatch,hne] using hx
  have heq : (Prod.fst : SpinPair→Configuration) =ᵐ[γ] Prod.snd := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact funext hx
  rw [← hc.1,← hc.2,Measure.map_congr heq]

theorem actual_stationary_small_pair_exists_unique_heatBath (F : Ultrafilter ℕ) (hF : (F:Filter ℕ)≤atTop)
    (a : ℕ→ℝ) (ha0 : a 0=0) (ha : Summable (fun r=>|a r|))
    (hθ : 2*(∑' r,|a r|)<1) :
    ∃ ν : Measure Configuration, IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      (∀ j, pairHeatBathLaw a j ν=ν) ∧
      ∀ μ : Measure Configuration, IsProbabilityMeasure μ →
        (∀ j,pairHeatBathLaw a j μ=μ) → μ=ν := by
  obtain ⟨ν,hν,hs,h⟩ := actual_summable_pair_stationary_specification F hF a ha0 ha
  letI := hν
  refine ⟨ν,hν,hs,h,?_⟩
  intro μ hμ hm
  letI := hμ
  exact actual_small_pair_heatBath_uniqueness a ha hθ μ ν hm h
#print axioms actual_stationary_small_pair_exists_unique_heatBath
end GibbsFit.Binary

