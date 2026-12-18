import FA1FLineActualClockBounds
import FA1FLineMaskedClock
open scoped BigOperators
noncomputable section
namespace FA1FLine
variable {A : Type*} [Fintype A]

def maskedMismatchIndicator (M N : ℤ→Bool) (x y : Layout) (j : ℤ) (l : List Ring) : ℝ :=
  if runMasked M l x j ≠ runMasked N l y j then 1 else 0

/-- Actual same-clock finite deterministic-size comparison at a site,
uniform in the size or location of the available finite refresh sites.
All clocks here are true physical line refreshes. -/
theorem actual_masked_line_shared_clock_finite_speed (site : A↪ℤ) [Nonempty A] {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (M N : ℤ→Bool) (x y : Layout) (j : ℤ) (d : ℕ)
    (HM : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → M i=N i)
    (H : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i) :
    clockExpectation site q t (maskedMismatchIndicator M N x y j) ≤ 2*t^d/(d.factorial:ℝ) := by
  let F (l : List Ring) := (appearances (ascendingTo j d) (l.map Prod.fst):ℝ)
  let G (l : List Ring) := (appearances (descendingTo j d) (l.map Prod.fst):ℝ)
  obtain ⟨hF,HF⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (ascendingTo j d)
  obtain ⟨hG,HG⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (descendingTo j d)
  have hsum : Summable (poissonWordTerm site q t (fun l=>F l+G l)) := by
    rw [poissonWordTerm_add]
    exact hF.add hG
  have hN (l : List Ring) : 0≤maskedMismatchIndicator M N x y j l := by unfold maskedMismatchIndicator; split <;> norm_num
  have HB (l : List Ring) : maskedMismatchIndicator M N x y j l≤F l+G l := by
    unfold maskedMismatchIndicator
    split
    · rename_i E
      rcases masked_disagreement_two_site_sequences l x y M N j d HM H E with h|h
      · exact (by dsimp [F]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤F l).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · exact (by dsimp [G]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤G l).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · positivity
  apply (clockExpectation_mono_of_summable site hq hQ ht hN HB hsum).trans
  rw [clockExpectation_add site q t hF hG]
  simp only [ascendingTo_length,descendingTo_length] at HF HG
  exact (add_le_add HF HG).trans_eq (by ring)

#print axioms actual_masked_line_shared_clock_finite_speed
end FA1FLine
