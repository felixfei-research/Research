import GibbsStagePairLift
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem pairHeatBath_invariant_of_local_tests (a : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (h : ∀ (z : ℤ) (S : Finset ℤ) (g : Cc)
      (_hg : ∀ x y : Configuration, (∀ j∈S,x j=y j) → g x=g y),
        (∫ x,generalPairHeatBathTest a ha z g x ∂ν) = ∫ x,g x ∂ν) :
    ∀ z, pairHeatBathLaw a z ν = ν := by
  intro z
  let κ := pairHeatBathLaw a z ν
  have h1 : κ univ = ν univ := by
    have he := (pairHeatBathLaw_test a ha z ν configurationOne).trans
      (h z ∅ configurationOne (fun _ _ _=>rfl))
    change (∫ _x,(1:ℝ) ∂κ) = ∫ _x,(1:ℝ) ∂ν at he
    have hh : κ.real univ=1 := by simpa using he
    exact ((ENNReal.toReal_eq_one_iff _).mp hh).trans (measure_univ (μ:=ν)).symm
  letI : IsProbabilityMeasure κ := ⟨h1.trans (measure_univ)⟩
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℤ=>Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders _ h1
  intro A hA
  obtain ⟨S,T,hT,rfl⟩ := (mem_measurableCylinders A).mp hA
  let g := generalCylinderTest S T
  have he := (pairHeatBathLaw_test a ha z ν g).trans (h z S g (generalCylinderTest_local S T))
  have hκ := generalCylinderTest_integral κ S T hT
  have hν' := generalCylinderTest_integral ν S T hT
  change (∫ x,g x ∂κ)=∫ x,g x ∂ν at he
  change (∫ x,g x ∂κ)=_ at hκ
  change (∫ x,g x ∂ν)=_ at hν'
  rw [hκ,hν'] at he
  exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp he
end GibbsFit.Binary

