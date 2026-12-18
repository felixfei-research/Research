import GibbsFullDLR
import GibbsDLRConverse
import GibbsInfiniteCylinderComparison
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary

def HasPairDLR (a : ℕ→ℝ) (ν : Measure Configuration) [IsFiniteMeasure ν] : Prop :=
  ∀ S : Finset ℤ, ∀ᵐ w ∂(ν.map (blockOutside S)), ∀ c : Word S,
    (blockConditional S ν w {c}).toReal =
      blockBoltzmann a S (joinBlock S (w,fun _=>false)) c

theorem actual_pairDLR_iff_full_single_site_specifications (a : ℕ→ℝ)
    (ha0 : a 0=0) (ha : Summable (fun r=>|a r|)) (ν : Measure Configuration)
    [IsProbabilityMeasure ν] :
    HasPairDLR a ν ↔ ∀ j, pairHeatBathLaw a j ν=ν := by
  refine ⟨fun h z=>multisite_DLR_implies_heatBath a ha ha0 ν z (h {z}),?_⟩
  exact fun h S => actual_multisite_DLR_conditional a ha ha0 ν S h

theorem actual_stationary_summable_pair_DLR_exists_unique (F : Ultrafilter ℕ) (hF : (F:Filter ℕ)≤atTop)
    (a : ℕ→ℝ) (ha0 : a 0=0) (ha : Summable (fun r=>|a r|)) (hθ : 2*(∑' r,|a r|)<1) :
    ∃ (ν : Measure Configuration) (_ : IsProbabilityMeasure ν), MeasurePreserving shift ν ν ∧
      HasPairDLR a ν ∧ ∀ (μ : Measure Configuration) (_ : IsProbabilityMeasure μ), HasPairDLR a μ → μ=ν := by
  obtain ⟨ν,hν,hs,h,hh⟩ := actual_stationary_small_pair_exists_unique_heatBath F hF a ha0 ha hθ
  letI := hν
  refine ⟨ν,hν,hs,(actual_pairDLR_iff_full_single_site_specifications a ha0 ha ν).mpr h,?_⟩
  intro μ hμ hm
  letI := hμ
  exact hh μ hμ ((actual_pairDLR_iff_full_single_site_specifications a ha0 ha μ).mp hm)

theorem actual_Dobrushin_comparison_for_full_DLR (a b : ℕ→ℝ)
    (ha0 : a 0=0) (hb0 : b 0=0) (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|))
    (hθ : 2*(∑' r,|a r|)<1) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasPairDLR a μ) (hν : HasPairDLR b ν)
    (S : Finset ℤ) (T : Set (S→Bool)) (hT : MeasurableSet T) :
    |μ.real (cylinder S T)-ν.real (cylinder S T)| ≤
      S.card * ((∑' r,|a r-b r|)/(1-2*(∑' r,|a r|))) :=
  actual_infinite_Dobrushin_cylinder_comparison a b ha hb hθ μ ν
    ((actual_pairDLR_iff_full_single_site_specifications a ha0 ha μ).mp hμ)
    ((actual_pairDLR_iff_full_single_site_specifications b hb0 hb ν).mp hν) S T hT
#print axioms actual_pairDLR_iff_full_single_site_specifications
#print axioms actual_stationary_summable_pair_DLR_exists_unique
#print axioms actual_Dobrushin_comparison_for_full_DLR
end GibbsFit.Binary

