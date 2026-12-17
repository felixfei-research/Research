import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic

open MeasureTheory
open scoped ENNReal

namespace NonMongeCoulombN3

/-- A deterministic selection cannot cover positive base mass when each
selected source set carries at least one third of that base mass, but its
prescribed outer image carries only one sixth. The input hypotheses isolate
the measure-theoretic step; they do not assert any Coulomb geometry or rate. -/
theorem branchSelection_null {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable I] (base source : Measure X) (target : Measure Y) (T : X → Y)
    (selected : I → Set X) (outerImage : I → Set Y)
    (hT : Measurable T) (hpush : Measure.map T source = target)
    (hmeas : ∀ i, MeasurableSet (outerImage i))
    (hpreimage : ∀ i, selected i ⊆ T ⁻¹' (outerImage i))
    (hfinite : ∀ i, base (selected i) ≠ ∞)
    (hsource : ∀ i, base (selected i) / 3 ≤ source (selected i))
    (htarget : ∀ i, target (outerImage i) = base (selected i) / 6) :
    base (⋃ i, selected i) = 0 := by
  apply measure_iUnion_null_iff.mpr
  intro i
  have hm : base (selected i) / 3 ≤ base (selected i) / 6 := calc
    _ ≤ source (selected i) := hsource i
    _ ≤ source (T ⁻¹' outerImage i) := measure_mono (hpreimage i)
    _ = (Measure.map T source) (outerImage i) := (Measure.map_apply hT (hmeas i)).symm
    _ = target (outerImage i) := by rw [hpush]
    _ = _ := htarget i
  have hright : base (selected i) / 6 ≠ ∞ := by
    exact ENNReal.div_ne_top (hfinite i) (by norm_num)
  have hreal := ENNReal.toReal_mono hright hm
  norm_num [ENNReal.toReal_div] at hreal
  have hz : (base (selected i)).toReal = 0 := by
    have hn : 0 ≤ (base (selected i)).toReal := ENNReal.toReal_nonneg
    linarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (hfinite i)

/-- In the four-choice Coulomb setting, the exact mass identities are
incompatible with a selection that covers a central set of positive mass. -/
theorem noFullBranchSelection {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (base source : Measure X) (target : Measure Y) (T : X → Y) (central : Set X)
    (selected : Fin 4 → Set X) (outerImage : Fin 4 → Set Y)
    (hT : Measurable T) (hpush : Measure.map T source = target)
    (hmeas : ∀ i, MeasurableSet (outerImage i))
    (hpreimage : ∀ i, selected i ⊆ T ⁻¹' (outerImage i))
    (hfinite : ∀ i, base (selected i) ≠ ∞)
    (hsource : ∀ i, base (selected i) / 3 ≤ source (selected i))
    (htarget : ∀ i, target (outerImage i) = base (selected i) / 6)
    (hpositive : 0 < base central) :
    ¬ central ⊆ ⋃ i, selected i := by
  intro hcover
  have hnull := branchSelection_null base source target T selected outerImage
    hT hpush hmeas hpreimage hfinite hsource htarget
  have hle := measure_mono (μ := base) hcover
  rw [hnull] at hle
  exact (not_le_of_gt hpositive) hle

#print axioms branchSelection_null
#print axioms noFullBranchSelection

end NonMongeCoulombN3
