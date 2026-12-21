import SteklovStripNegativeSpan
import SteklovStripDispersion
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The strict integer rounding in the actual Dirichlet-end strip witness.
Both families are counted as real smooth tests, with finite dimensional
lower bound for the negative index (not a supplied spectral count).
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SharpSteklov

def strictPositiveIndexCount (z : ℝ) : ℕ := ⌈z⌉₊ - 1

theorem strictPositiveIndexCount_lt {z : ℝ} (n : Fin (strictPositiveIndexCount z)) :
    ((n.val+1 : ℕ) : ℝ) < z := by
  have h := n.isLt
  change n.val < ⌈z⌉₊ - 1 at h
  exact Nat.lt_ceil.mp (by omega)

theorem strictPositiveIndexCount_lower (z : ℝ) :
    z-1 ≤ (strictPositiveIndexCount z : ℝ) := by
  by_cases h : 0 < z
  · have hc : 1 ≤ ⌈z⌉₊ := Nat.one_le_ceil_iff.mpr h
    rw [strictPositiveIndexCount,Nat.cast_sub hc,Nat.cast_one]
    exact sub_le_sub_right (Nat.le_ceil z) 1
  · have hz : z ≤ 0 := le_of_not_gt h
    have hc : (0 : ℝ) ≤ (strictPositiveIndexCount z : ℝ) := Nat.cast_nonneg _
    linarith

private theorem longfreq_mul_height_lt {L h z : ℝ} (hL : 0 < L) (hh : 0 < h)
    (n : Fin (strictPositiveIndexCount (L*z/(Real.pi*h)))) :
    longfreq L n.val*h < z := by
  have hc := strictPositiveIndexCount_lt n
  have e := (lt_div_iff₀ (mul_pos Real.pi_pos hh)).mp hc
  calc
    _ = (((n.val+1 : ℕ) : ℝ) *(Real.pi*h))/L := by simp only [longfreq,div_eq_mul_inv]; ring
    _ < z := (div_lt_iff₀ hL).2 (by simpa only [mul_comm z L] using e)

private theorem odd_root_pos_of_index {s : ℝ}
    (L h : ℝ) (n : Fin (strictPositiveIndexCount (L*stripRootOdd s/(Real.pi*h)))) : 1 < s := by
  by_contra hs
  have z : strictPositiveIndexCount (L*stripRootOdd s/(Real.pi*h)) = 0 := by
    rw [stripRootOdd_zero hs]
    have h0 : ⌈(0 : ℝ)⌉₊ = 0 := Nat.ceil_eq_zero.mpr le_rfl
    simp [strictPositiveIndexCount,h0]
  exact Nat.not_lt_zero n.val (n.isLt.trans_le z.le)

/-- Exact mixed-strip witness count with both physical branches and strict cut. -/
theorem actual_rectangular_D_strip_count {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) :
    ∃ W : Submodule ℝ PlanarTest,
      Module.finrank ℝ W =
        strictPositiveIndexCount (L*stripRootEven (t*h)/(Real.pi*h)) +
          strictPositiveIndexCount (L*stripRootOdd (t*h)/(Real.pi*h)) ∧
      (L*t/Real.pi * stripCountProfile (t*h)-2 ≤ (Module.finrank ℝ W : ℝ)) ∧
      (∀ u ∈ W, ContDiff ℝ ⊤ (fun z : ℝ × ℝ => u z.1 z.2) ∧
        (∀ y, u 0 y = 0 ∧ u L y = 0)) ∧
      (∀ u ∈ W, u ≠ 0 → stripForm L h t u < 0) ∧
      (∀ u ∈ W, u ≠ 0 →
        ∃ x ∈ Set.Icc 0 L, u x h ≠ 0 ∨ u x (-h) ≠ 0) := by
  let x := stripRootEven (t*h)
  let y := stripRootOdd (t*h)
  let a := L*x/(Real.pi*h)
  let b := L*y/(Real.pi*h)
  let N := strictPositiveIndexCount a
  let M := strictPositiveIndexCount b
  let J : Fin N ⊕ Fin M → StripModeIndex
    | Sum.inl n => (n.val,false)
    | Sum.inr n => (n.val,true)
  have hJ : Function.Injective J := by
    intro i j e
    cases i with
    | inl ii =>
      cases j with
      | inl jj => exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst e))
      | inr jj =>
        have he : false = true := congrArg Prod.snd e
        cases he
    | inr ii =>
      cases j with
      | inl jj =>
        have he : true = false := congrArg Prod.snd e
        cases he
      | inr jj => exact congrArg Sum.inr (Fin.ext (congrArg Prod.fst e))
  have hEven := stripRootEven_spec (mul_pos ht hh)
  have he (i : Fin N ⊕ Fin M) : stripModeEigen L h (J i) < t := by
    cases i with
    | inl n =>
      have hs : longfreq L n.val*h < x := longfreq_mul_height_lt hL hh n
      have e := evenDisp_strictMonoOn (mul_pos (longfreq_positive hL n.val) hh) hEven.1 hs
      change evenDisp (longfreq L n.val*h) < evenDisp (stripRootEven (t*h)) at e
      rw [hEven.2] at e
      change stripModeEigen L h (n.val,false) < t
      apply (mul_lt_mul_iff_left₀ hh).mp
      rw [even_mode_scaled]
      exact e
    | inr n =>
      have ho : 1 < t*h := odd_root_pos_of_index L h n
      have hOdd := stripRootOdd_spec ho
      have hs : longfreq L n.val*h < y := longfreq_mul_height_lt hL hh n
      have e := oddDisp_strictMonoOn (mul_pos (longfreq_positive hL n.val) hh) hOdd.1 hs
      change oddDisp (longfreq L n.val*h) < oddDisp (stripRootOdd (t*h)) at e
      rw [hOdd.2] at e
      change stripModeEigen L h (n.val,true) < t
      apply (mul_lt_mul_iff_left₀ hh).mp
      rw [odd_mode_scaled]
      exact e
  obtain ⟨W,hD,hSm,hNeg,hNonzero⟩ := actual_rectangular_strip_negative_span hL hh J hJ he
  have hDim : Module.finrank ℝ W = N+M := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using hD
  refine ⟨W,hDim,?_,hSm,hNeg,hNonzero⟩
  have hscale : L*t/Real.pi*stripCountProfile (t*h) = a+b := by
    dsimp [stripCountProfile,a,b,x,y]
    field_simp [Real.pi_ne_zero,hh.ne',ht.ne'] <;> ring
  rw [hscale,hDim,Nat.cast_add]
  have ha := strictPositiveIndexCount_lower a
  have hb := strictPositiveIndexCount_lower b
  change a-1 ≤ (N : ℝ) at ha
  change b-1 ≤ (M : ℝ) at hb
  linarith

#print axioms actual_rectangular_D_strip_count

end SharpSteklov
