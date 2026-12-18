import ZwartTailProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open Finset Set MeasureTheory
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

noncomputable def Trace.preActive (X : Trace I) (s : ℝ) : Finset I :=
  X.jobs.filter fun i => X.birth i < s ∧ s ≤ X.leave i

theorem cap_controls_pre (X : Trace I) (T s : ℝ) (M : ℕ)
    (hcap : capped X T M) (hs : 0 < s) (hT : s ≤ T) :
    (X.preActive s).card ≤ M := by
  by_cases hE : (X.preActive s).Nonempty
  · obtain ⟨j, hj, hmax⟩ := (X.preActive s).exists_max_image X.birth hE
    have hj' := mem_filter.mp hj
    have h0 := X.birth_nonneg j hj'.1
    exact (card_le_card (show X.preActive s ⊆ X.active (X.birth j) by
      intro i hi
      obtain ⟨hib, his, hil⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hib, hmax i hi, hj'.2.1.trans_le hil⟩)).trans
      (hcap (X.birth j) ⟨h0, hj'.2.1.le.trans hT⟩)
  · have he : X.preActive s = ∅ := not_nonempty_iff_eq_empty.mp hE
    simp [he]

noncomputable def markedViolations (X : Trace I) (K T m : ℝ) (M : ℕ) :=
  ((X.eligible K T).filter (fun i => (X.preActive (X.birth i)).card ≤ M ∧
    m < ((X.pre K (X.birth i)).card : ℝ))).card

theorem campbell_arrival_bound (μ : Measure Ω) (X : Ω → Trace I)
    (K T m : ℝ) (M : ℕ) {q v : ℝ≥0∞}
    (hM : Measurable fun x => (markedViolations (X x) K T m M : ℝ≥0∞))
    (hCampbell : (∫⁻ x, (markedViolations (X x) K T m M : ℝ≥0∞) ∂μ) = q * v) :
    μ {x | capped (X x) T M ∧ arrivalBad (X x) K T m} ≤ q * v := by
  have hsub : {x | capped (X x) T M ∧ arrivalBad (X x) K T m} ⊆
      {x | (1:ℝ≥0∞) ≤ markedViolations (X x) K T m M} := by
    rintro x ⟨hc, i, hi, hbad⟩
    have he := mem_filter.mp hi
    have hne : ((X x).eligible K T |>.filter fun j =>
        ((X x).preActive ((X x).birth j)).card ≤ M ∧
        m < (((X x).pre K ((X x).birth j)).card : ℝ)).Nonempty :=
      ⟨i, mem_filter.mpr ⟨hi, cap_controls_pre (X x) T ((X x).birth i) M hc he.2.1 he.2.2.1, hbad⟩⟩
    have hcard : 1 ≤ markedViolations (X x) K T m M := card_pos.mpr hne
    exact_mod_cast hcard
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) hM.aemeasurable (1 : ℝ≥0∞)
  rw [one_mul, hCampbell] at h1
  exact (measure_mono hsub).trans h1

end ZwartStationary
