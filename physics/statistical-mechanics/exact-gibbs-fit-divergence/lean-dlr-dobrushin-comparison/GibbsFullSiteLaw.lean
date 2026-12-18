import GibbsMeasureHeatBath
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

noncomputable def generalCylinderTest (S : Finset ℤ) (T : Set (S → Bool)) : Cc := by
  classical
  let U : Set Configuration := cylinder S T
  have hproj : Continuous (fun x : Configuration => fun j : S => x j.val) :=
    continuous_pi (fun j=>continuous_apply j.val)
  have hc : IsClopen U := (isClopen_discrete T).preimage hproj
  exact ⟨⟨U.indicator 1,hc.continuous_indicator continuous_const⟩,HasCompactSupport.of_compactSpace _⟩

theorem generalCylinderTest_local (S : Finset ℤ) (T : Set (S → Bool)) :
    ∀ (x y : Configuration), (∀ j∈S,x j=y j) → generalCylinderTest S T x=generalCylinderTest S T y := by
  classical
  intro x y h
  have he : (fun j : S=>x j.val) = (fun j : S=>y j.val) := funext (fun j=>h j.val j.property)
  have hx : x ∈ cylinder S T ↔ y ∈ cylinder S T := by
    change (fun j : S => x j.val) ∈ T ↔ (fun j : S => y j.val) ∈ T
    rw [he]
  change (cylinder S T).indicator 1 x = (cylinder S T).indicator 1 y
  by_cases hv : x ∈ cylinder S T
  · rw [indicator_of_mem hv,indicator_of_mem (hx.mp hv)]
    rfl
  · rw [indicator_of_notMem hv,indicator_of_notMem (fun hy=>hv (hx.mpr hy))]

theorem generalCylinderTest_integral (ν : Measure Configuration) (S : Finset ℤ)
    (T : Set (S→Bool)) (hT : MeasurableSet T) :
    (∫ x,generalCylinderTest S T x ∂ν) = ν.real (cylinder S T) :=
  integral_indicator_one hT.cylinder

theorem actual_summable_pair_stationary_specification (F : Ultrafilter ℕ)
    (hF : (F:Filter ℕ)≤atTop) (a : ℕ→ℝ) (ha0 : a 0=0)
    (ha : Summable (fun r=>|a r|)) :
    ∃ ν : Measure Configuration, IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      ∀ z, pairHeatBathLaw a z ν = ν := by
  obtain ⟨ν,hν,hs,h⟩ := actual_stationary_summable_pair_single_site F hF a ha0 ha
  letI := hν
  refine ⟨ν,hν,hs,?_⟩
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
#print axioms actual_summable_pair_stationary_specification
end GibbsFit.Binary

