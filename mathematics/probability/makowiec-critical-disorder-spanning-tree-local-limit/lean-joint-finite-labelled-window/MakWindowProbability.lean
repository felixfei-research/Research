import MakWindowError
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
open MeasureTheory Filter Set Finset
open scoped ENNReal
namespace MakWindow
variable {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]

noncomputable def windowBadMass (B B₂ : Ω → V → Finset V)
    (bad : Ω → V → Prop) (M : ℕ) (ω : Ω) (x y : V) : ℝ≥0∞ := by
  classical
  exact if y ∈ B ω x ∧ (B₂ ω x).card ≤ M ∧ bad ω y then 1 else 0

open Classical in
theorem windowBadMass_in (B B₂ : Ω → V → Finset V)
    (hSym : ∀ ω x y, y∈B ω x → x∈B ω y)
    (hIncl : ∀ ω x y, y∈B ω x → B ω y ⊆ B₂ ω x)
    (bad : Ω → V → Prop) (M : ℕ) (ω : Ω) (y : V) :
    (∑' i, windowBadMass B B₂ bad M ω i y) ≤
      if bad ω y then (M:ℝ≥0∞) else 0 := by
  classical
  unfold windowBadMass
  by_cases hb : bad ω y
  · simp only [hb, and_true, if_true]
    by_cases h : ∃ x, y∈B ω x ∧ (B₂ ω x).card ≤ M
    · obtain ⟨x,hxy,hM⟩ := h
      calc
        _ ≤ ∑' i, if i∈B ω y then (1:ℝ≥0∞) else 0 :=
          ENNReal.tsum_le_tsum fun i => by
            split_ifs with hi hj hj
            · exact le_rfl
            · exact (hj (hSym ω i y hi.1)).elim
            · exact zero_le _
            · exact le_rfl
        _ = ((B ω y).card : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := B ω y) (fun i hi => if_neg hi)]
          simp
        _ ≤ _ := Nat.cast_le.mpr ((card_le_card (hIncl ω x y hxy)).trans hM)
    · have hh (i : V) : ¬ (y∈B ω i ∧ (B₂ ω i).card ≤ M) := fun h' => h ⟨i,h'⟩
      simp [hh]
  · simp [hb]

/-- The selected root is arbitrary on a unimodular law; an explicit
mass transport moves each local error back to the perturbed vertex.
The only window-size input is tightness of the actual doubled ball. -/
theorem rooted_window_bad_probability (μ : Measure Ω) (r : Ω → V)
    (B B₂ : Ω → V → Finset V)
    (hSym : ∀ ω x y, y∈B ω x → x∈B ω y)
    (hIncl : ∀ ω x y, y∈B ω x → B ω y ⊆ B₂ ω x)
    (error : Ω → V → ℝ≥0∞) (t : ℝ≥0∞) (ht : t≠0) (ht' : t≠∞)
    (hm : Measurable (fun ω => error ω (r ω))) (M : ℕ)
    (hWmeas : MeasurableSet {ω | (B₂ ω (r ω)).card≤M ∧ ∃ y∈B ω (r ω), t ≤ error ω y})
    (hMTP :
      (∫⁻ ω, ∑' j, windowBadMass B B₂ (fun ω v => t ≤ error ω v) M ω (r ω) j ∂μ) =
      ∫⁻ ω, ∑' i, windowBadMass B B₂ (fun ω v => t ≤ error ω v) M ω i (r ω) ∂μ) :
    μ {ω | ∃ y∈B ω (r ω), t ≤ error ω y} ≤
      μ {ω | M < (B₂ ω (r ω)).card} +
        (M : ℝ≥0∞)*((∫⁻ ω, error ω (r ω) ∂μ)/t) := by
  classical
  let A : Set Ω := {ω | ∃ y∈B ω (r ω), t ≤ error ω y}
  let U : Set Ω := {ω | M < (B₂ ω (r ω)).card}
  let W : Set Ω := {ω | (B₂ ω (r ω)).card≤M ∧ ω∈A}
  have hsub : A⊆U∪W := by
    intro ω h
    by_cases hh : ω∈U
    · exact Or.inl hh
    · exact Or.inr ⟨le_of_not_gt hh,h⟩
  suffices hW : μ W ≤ (M : ℝ≥0∞)*((∫⁻ ω, error ω (r ω) ∂μ)/t) from
    (measure_mono hsub).trans ((measure_union_le U W).trans (add_le_add_left hW _))
  have htest : W⊆{ω | 1 ≤ ∑' j, windowBadMass B B₂ (fun ω v => t≤error ω v) M ω (r ω) j} := by
    intro ω h
    obtain ⟨hM,j,hj,hb⟩ := h
    have heq : windowBadMass B B₂ (fun ω v => t≤error ω v) M ω (r ω) j = 1 :=
      if_pos ⟨hj,hM,hb⟩
    rw [mem_setOf_eq, ← heq]
    exact ENNReal.le_tsum j
  have hLower :
      (∫⁻ ω, W.indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ) ≤
       ∫⁻ ω, ∑' j, windowBadMass B B₂ (fun ω v => t ≤ error ω v) M ω (r ω) j ∂μ := by
    apply lintegral_mono
    intro ω
    by_cases h : ω∈W
    · simpa [h] using htest h
    · simp [h]
  calc
    μ W ≤ ∫⁻ ω, W.indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ := by
      exact (lintegral_indicator_one (s := W) hWmeas).ge
    _ ≤ _ := hLower
    _ = _ := hMTP
    _ ≤ ∫⁻ ω, if t ≤ error ω (r ω) then (M:ℝ≥0∞) else 0 ∂μ :=
      by
        apply lintegral_mono
        intro ω
        have h := windowBadMass_in B B₂ hSym hIncl (fun z v => t ≤ error z v) M ω (r ω)
        by_cases hh : t ≤ error ω (r ω) <;> simpa [hh] using h
    _ = (M:ℝ≥0∞)*μ {ω | t ≤ error ω (r ω)} := by
      have hS : MeasurableSet {ω | t ≤ error ω (r ω)} := measurableSet_le measurable_const hm
      simpa [Set.indicator] using (lintegral_indicator_const hS (M:ℝ≥0∞))
    _ ≤ _ := mul_le_mul_left' (meas_ge_le_lintegral_div hm.aemeasurable ht ht') _
end MakWindow
