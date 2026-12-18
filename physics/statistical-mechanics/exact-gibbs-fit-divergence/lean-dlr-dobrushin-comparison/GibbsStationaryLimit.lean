import GibbsCompactLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Metrizable.Urysohn
open scoped ENNReal
open Set Filter MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem configuration_shift_continuous : Continuous shift :=
  continuous_pi (fun j => continuous_apply (j+1))

noncomputable def shiftCompact (f : Cc) : Cc :=
  ⟨⟨f ∘ shift, f.continuous.comp configuration_shift_continuous⟩,
    HasCompactSupport.of_compactSpace _⟩

theorem weak_ultralimit_stationary (F : Ultrafilter ℕ)
    (μ : ℕ → Measure Configuration) (hμ : ∀ n,MeasurePreserving shift (μ n) (μ n))
    (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (ht : ∀ f : Cc, Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (nhds (∫ x,f x ∂ν))) :
    MeasurePreserving shift ν ν := by
  have hs := configuration_shift_continuous.measurable
  refine ⟨hs,?_⟩
  let νA : FiniteMeasure Configuration := ⟨ν.map shift, inferInstance⟩
  let νB : FiniteMeasure Configuration := ⟨ν, inferInstance⟩
  have hEq : νA = νB := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let fc : Cc := ⟨f.toContinuousMap,HasCompactSupport.of_compactSpace _⟩
    have hI (m : Measure Configuration) : (∫ x,fc x ∂m.map shift) = ∫ x,shiftCompact fc x ∂m := by
      change (∫ x,fc.toContinuousMap x ∂m.map shift) = _
      exact integral_map hs.aemeasurable fc.continuous.aestronglyMeasurable
    have he (n : ℕ) : (∫ x,shiftCompact fc x ∂μ n) = ∫ x,fc x ∂μ n := by
      rw [← hI,(hμ n).map_eq]
    have ha := (ht (shiftCompact fc)).congr he
    have hb := tendsto_nhds_unique ha (ht fc)
    change (∫ x,fc x ∂(ν.map shift)) = ∫ x,fc x ∂ν
    rwa [hI]
  exact congrArg FiniteMeasure.toMeasure hEq
noncomputable def cylinderIndicator (b : Block k) : Cc := by
  let S : Set Configuration := cut (k+1) ⁻¹' {b}
  have hc : Continuous (cut (k+1)) := continuous_pi (fun j => continuous_apply (j.val:ℤ))
  have hs : IsClopen S := (isClopen_discrete {b}).preimage hc
  exact ⟨⟨S.indicator 1,hs.continuous_indicator continuous_const⟩,HasCompactSupport.of_compactSpace _⟩
theorem cylinderIndicator_integral (ν : Measure Configuration) (b : Block k) :
    (∫ x,cylinderIndicator b x ∂ν) = cylinderMass ν b := by
  unfold cylinderMass
  exact integral_indicator_one ((cut_measurable _) (measurableSet_singleton _))
theorem weak_ultralimit_cylinders (F : Ultrafilter ℕ)
    (μ : ℕ → Measure Configuration) (ν : Measure Configuration)
    (ht : ∀ f : Cc, Tendsto (fun n => ∫ x,f x ∂μ n) (F:Filter ℕ) (nhds (∫ x,f x ∂ν))) :
    Tendsto (fun n => (cylinderMass (k:=k) (μ n))) (F:Filter ℕ) (nhds (cylinderMass ν)) := by
  apply tendsto_pi_nhds.mpr
  intro b
  simpa only [cylinderIndicator_integral] using ht (cylinderIndicator b)

theorem actual_periodic_profile_stationary_realization (F : Ultrafilter ℕ)
    (f : Block k→ℝ) (p : Block k→ℝ) (e : ℕ→ℕ)
    (h : Tendsto (fun n=>periodicGibbsFlow f (e n)) (F:Filter ℕ) (nhds p)) :
    ∃ ν : Measure Configuration, IsProbabilityMeasure ν ∧
      MeasurePreserving shift ν ν ∧ cylinderMass ν = p := by
  let μ := fun n => periodicThermalLaw f (e n)
  obtain ⟨ν,hν,ht⟩ := exists_actual_weak_ultralimit F μ (fun _=>inferInstance)
  letI := hν
  refine ⟨ν,hν,weak_ultralimit_stationary F μ (fun n=>periodicThermalLaw_stationary _ _) ν ht,?_⟩
  have hh := weak_ultralimit_cylinders (k:=k) F μ ν ht
  simp only [μ,periodicThermalLaw_cylinderMass] at hh
  exact tendsto_nhds_unique hh h
#print axioms actual_periodic_profile_stationary_realization
end GibbsFit.Binary

