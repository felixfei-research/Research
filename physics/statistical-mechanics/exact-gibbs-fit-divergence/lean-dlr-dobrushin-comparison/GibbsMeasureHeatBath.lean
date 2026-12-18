import GibbsDLRExist
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open scoped BigOperators ENNReal
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem configuration_update_continuous (z : ℤ) (b : Bool) :
    Continuous (fun x : Configuration=>update x z b) := by
  apply continuous_pi
  intro j
  by_cases hj : j=z
  · subst j
    simpa using (continuous_const : Continuous (fun _ : Configuration => b))
  · simpa only [update_of_ne hj] using (continuous_apply j : Continuous (fun x : Configuration=>x j))

noncomputable def pairHeatBathLaw (a : ℕ→ℝ) (z : ℤ) (ν : Measure Configuration) :
    Measure Configuration :=
  (ν.withDensity (fun x => ((generalPairKernel a z x).toNNReal : ℝ≥0∞))).map
    (fun x=>update x z true) +
  (ν.withDensity (fun x => ((1-generalPairKernel a z x).toNNReal : ℝ≥0∞))).map
    (fun x=>update x z false)

set_option maxHeartbeats 600000 in
theorem pairHeatBathLaw_test (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (z : ℤ)
    (ν : Measure Configuration) [IsProbabilityMeasure ν] (g : Cc) :
    (∫ x,g x ∂pairHeatBathLaw a z ν) = ∫ x,generalPairHeatBathTest a ha z g x ∂ν := by
  let p := generalPairKernel a z
  have hp : Continuous p := generalPairKernel_continuous a ha z
  have hp0 (x : Configuration) : 0≤p x := (logistic_pos _).le
  have hp1 (x : Configuration) : p x≤1 := (logistic_lt_one _).le
  let A : Measure Configuration :=
     (ν.withDensity (fun x => ((p x).toNNReal : ℝ≥0∞))).map (fun x=>update x z true)
  let B : Measure Configuration :=
     (ν.withDensity (fun x => ((1-p x).toNNReal : ℝ≥0∞))).map (fun x=>update x z false)
  have hmA : A ≤ ν.map (fun x=>update x z true) := by
    refine Measure.map_mono ?_ (configuration_update_continuous z true).measurable
    have hle : (fun x => ((p x).toNNReal : ℝ≥0∞)) ≤ᵐ[ν] (fun _=>1) := by
      apply Eventually.of_forall
      intro x
      have h' : (p x).toNNReal ≤ 1 := by simpa using Real.toNNReal_mono (hp1 x)
      exact ENNReal.coe_le_coe.mpr h'
    exact (withDensity_mono hle).trans_eq withDensity_one
  have hmB : B ≤ ν.map (fun x=>update x z false) := by
    refine Measure.map_mono ?_ (configuration_update_continuous z false).measurable
    have hle : (fun x => ((1-p x).toNNReal : ℝ≥0∞)) ≤ᵐ[ν] (fun _=>1) := by
      apply Eventually.of_forall
      intro x
      have h' : (1-p x).toNNReal ≤ 1 := by simpa using Real.toNNReal_mono (sub_le_self 1 (hp0 x))
      exact ENNReal.coe_le_coe.mpr h'
    exact (withDensity_mono hle).trans_eq withDensity_one
  letI : IsFiniteMeasure A := isFiniteMeasure_of_le _ hmA
  letI : IsFiniteMeasure B := isFiniteMeasure_of_le _ hmB
  change (∫ x,g x ∂(A+B)) = _
  have hadd := integral_add_measure (μ:=A) (ν:=B)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  change (∫ x,g x ∂(A+B)) = ((∫ x,g x ∂A)+(∫ x,g x ∂B)) at hadd
  rw [hadd]
  have hA : (∫ x,g x ∂A) = ∫ x,p x*g (update x z true) ∂ν := by
    change (∫ x,g.toContinuousMap x ∂A) = _
    unfold A
    rw [integral_map (configuration_update_continuous z true).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_smul (hp.measurable.real_toNNReal)]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hp0 _)]
    rfl
  have hB : (∫ x,g x ∂B) = ∫ x,(1-p x)*g (update x z false) ∂ν := by
    change (∫ x,g.toContinuousMap x ∂B) = _
    unfold B
    rw [integral_map (configuration_update_continuous z false).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_smul ((measurable_const.sub hp.measurable).real_toNNReal)]
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (sub_nonneg.mpr (hp1 _))]
    rfl
  rw [hA,hB]
  have h1 : Continuous (fun x=>p x*g (update x z true)) :=
    hp.mul (g.continuous.comp (configuration_update_continuous z true))
  have h2 : Continuous (fun x=>(1-p x)*g (update x z false)) :=
    (continuous_const.sub hp).mul (g.continuous.comp (configuration_update_continuous z false))
  rw [← integral_add (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rfl
end GibbsFit.Binary

