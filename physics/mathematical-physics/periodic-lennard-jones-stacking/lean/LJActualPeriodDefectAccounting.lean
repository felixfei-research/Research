import LJActualRegistryLocalLags

noncomputable section
open scoped BigOperators

namespace LJStacking

def defectAt {N : ℕ} (s : Registry N) (i : ZMod N) : ℝ :=
  |flag s (shift i 1) - flag s i|

def windowDefect {N : ℕ} (s : Registry N) (i : ZMod N) (l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range l, defectAt s (shift i j)

def endpointWeight {N : ℕ} (s : Registry N) (i : ZMod N) (l : ℕ) : ℝ :=
  (flag s i + flag s (shift i l)) / 2

def windowReference {N : ℕ} (s : Registry N) (i : ZMod N) (l : ℕ) : ℝ :=
  (1 - endpointWeight s i l) * HCP (l+2) + endpointWeight s i l * FCC (l+2)

theorem flag_window_constant {N : ℕ} (s : Registry N) (i : ZMod N) (l : ℕ)
    (h : ∀ j < l, flag s (shift i (j+1)) = flag s (shift i j)) :
    ∀ j ≤ l, flag s (shift i j) = flag s i := by
  intro j
  induction j with
  | zero => intro _; rw [shift_zero]
  | succ j ih =>
      intro hj
      exact (h j (by omega)).trans (ih (by omega))

theorem windowReference_bounds {N : ℕ} (s : Registry N) (i : ZMod N) (l : ℕ) :
    0 ≤ windowReference s i l ∧ windowReference s i l ≤ 1 := by
  have hW₁ : 0 ≤ endpointWeight s i l := by
    unfold endpointWeight
    linarith only [(flag_bounds s i).1, (flag_bounds s (shift i l)).1]
  have hW₂ : endpointWeight s i l ≤ 1 := by
    unfold endpointWeight
    linarith only [(flag_bounds s i).2, (flag_bounds s (shift i l)).2]
  have hH : 0 ≤ HCP (l+2) ∧ HCP (l+2) ≤ 1 := by unfold HCP; split <;> norm_num
  have hF : 0 ≤ FCC (l+2) ∧ FCC (l+2) ≤ 1 := by unfold FCC; split <;> norm_num
  unfold windowReference
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hW₂) hH.1) (mul_nonneg hW₁ hF.1)
  · calc
      _ ≤ (1 - endpointWeight s i l) * 1 + endpointWeight s i l * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hH.2 (sub_nonneg.mpr hW₂))
          (mul_le_mul_of_nonneg_left hF.2 hW₁)
      _ = 1 := by ring

theorem defectAt_of_different {N : ℕ} (s : Registry N) (i : ZMod N)
    (h : flag s (shift i 1) ≠ flag s i) : defectAt s i = 1 := by
  rcases flag_cases s i with ha | ha <;> rcases flag_cases s (shift i 1) with hb | hb <;>
    simp [defectAt, ha, hb] at h ⊢

/-- Exact symmetric endpoint reference, with one cost for each occurrence of a switch.
The window lengths are not restricted by the period. -/
theorem window_error_le_switches {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N)
    (l : ℕ) :
    |equalLag s i (l+2) - windowReference s i l| ≤ windowDefect s i l := by
  classical
  by_cases h : ∀ j < l, flag s (shift i (j+1)) = flag s (shift i j)
  · have hconst := flag_window_constant s i l h
    have hw : endpointWeight s i l = flag s i := by
      unfold endpointWeight
      rw [hconst l le_rfl]
      ring
    have hn : 0 ≤ windowDefect s i l := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    rcases flag_cases s i with h₀ | h₁
    · have hH := equalLag_local_HCP s hs i (l+2) (fun j hj => (hconst j (by omega)).trans h₀)
      have hRef : windowReference s i l = HCP (l+2) := by simp [windowReference, hw, h₀]
      rw [hH, hRef, sub_self, abs_zero]
      exact hn
    · have hF := equalLag_local_FCC s hs i (l+2) (by omega)
        (fun j hj => (hconst j (by omega)).trans h₁)
      have hRef : windowReference s i l = FCC (l+2) := by simp [windowReference, hw, h₁]
      rw [hF, hRef, sub_self, abs_zero]
      exact hn
  · push_neg at h
    obtain ⟨j,hj,hne⟩ := h
    have hjd : defectAt s (shift i j) = 1 := defectAt_of_different s _ (by
      rw [shift_add]
      exact hne)
    have hD : 1 ≤ windowDefect s i l := by
      rw [← hjd]
      exact Finset.single_le_sum (fun k _ => abs_nonneg
        (flag s (shift (shift i k) 1) - flag s (shift i k))) (Finset.mem_range.mpr hj)
    have hEq := equalLag_bounds s i (l+2)
    have hRef := windowReference_bounds s i l
    have hOne : |equalLag s i (l+2) - windowReference s i l| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith only [hEq.1, hRef.2], by linarith only [hEq.2,hRef.1]⟩
    exact hOne.trans hD

section Period
variable {N : ℕ} [NeZero N]

def defectCount (s : Registry N) : ℝ := ∑ i, defectAt s i
def flagsTotal (s : Registry N) : ℝ := ∑ i, flag s i
def equalityTotal (s : Registry N) (m : ℕ) : ℝ := ∑ i, equalLag s i m

def f (s : Registry N) : ℝ := flagsTotal s / (N : ℝ)
def q (s : Registry N) (m : ℕ) : ℝ := equalityTotal s m / (N : ℝ)

theorem periodic_sum_shift (m : ℕ) (g : ZMod N → ℝ) :
    (∑ i, g (shift i m)) = ∑ i, g i := (shiftPerm N m).sum_comp g

theorem sum_windowDefect (s : Registry N) (l : ℕ) :
    (∑ i, windowDefect s i l) = (l : ℝ) * defectCount s := by
  unfold windowDefect
  rw [Finset.sum_comm]
  simp only [periodic_sum_shift]
  change (∑ _ ∈ Finset.range l, defectCount s) = _
  simp [Finset.sum_const, nsmul_eq_mul]

theorem sum_endpointWeight (s : Registry N) (l : ℕ) :
    (∑ i, endpointWeight s i l) = flagsTotal s := by
  unfold endpointWeight
  calc
    _ = (∑ i, (flag s i + flag s (shift i l))) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_add_distrib, periodic_sum_shift]
      unfold flagsTotal
      ring

theorem sum_windowReference (s : Registry N) (l : ℕ) :
    (∑ i, windowReference s i l) =
      ((N : ℝ) - flagsTotal s) * HCP (l+2) + flagsTotal s * FCC (l+2) := by
  have h (i : ZMod N) : windowReference s i l =
      HCP (l+2) + (FCC (l+2) - HCP (l+2))*endpointWeight s i l := by
    unfold windowReference
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_endpointWeight, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem q_two (s : Registry N) (hs : Admissible s) : q s 2 = 1 - f s := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold q f equalityTotal flagsTotal
  simp only [equalLag_two s hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one]
  field_simp [hN] <;> ring

private theorem flag_product (s : Registry N) (i : ZMod N) :
    flag s i * flag s (shift i 1) = (flag s i + flag s (shift i 1) - defectAt s i) / 2 := by
  rcases flag_cases s i with ha | ha <;> rcases flag_cases s (shift i 1) with hb | hb <;>
    norm_num [defectAt, ha, hb]

theorem q_three (s : Registry N) (hs : Admissible s) :
    q s 3 = f s - defectCount s / (2*(N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hsum : equalityTotal s 3 = (flagsTotal s + flagsTotal s - defectCount s) / 2 := by
    unfold equalityTotal
    simp only [equalLag_three s hs, flag_product, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, periodic_sum_shift] <;> rfl
  rw [q, hsum, f]
  field_simp [hN] <;> ring

theorem mass_error_le (s : Registry N) (hs : Admissible s) (l : ℕ) :
    |equalityTotal s (l+2) -
      (((N : ℝ)-flagsTotal s)*HCP (l+2)+flagsTotal s*FCC (l+2))| ≤ (l : ℝ)*defectCount s := by
  rw [equalityTotal, ← sum_windowReference, ← Finset.sum_sub_distrib, ← sum_windowDefect]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => window_error_le_switches s hs i l))

/-- The literal all-lag coherent chord error. Its denominator is the actual period,
and wrapped occurrences in long windows have been counted with multiplicity. -/
theorem q_lag_defect (s : Registry N) (hs : Admissible s) (l : ℕ) :
    |q s (l+2) - ((1-f s)*HCP (l+2)+f s*FCC (l+2))| ≤
      (l : ℝ)*defectCount s / (N : ℝ) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have heq : q s (l+2) - ((1-f s)*HCP (l+2)+f s*FCC (l+2)) =
      (equalityTotal s (l+2) - (((N : ℝ)-flagsTotal s)*HCP (l+2)+flagsTotal s*FCC (l+2))) /
        (N : ℝ) := by
    unfold q f
    field_simp [hN.ne'] <;> ring
  rw [heq, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (mass_error_le s hs l) hN.le

theorem f_bounds (s : Registry N) : 0 ≤ f s ∧ f s ≤ 1 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold f
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => (flag_bounds s i).1)) hN.le
  · apply (div_le_iff₀ hN).2
    rw [one_mul]
    calc
      flagsTotal s ≤ ∑ _i : ZMod N, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (flag_bounds s i).2)
      _ = (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

theorem defectCount_pos_of_mixed (s : Registry N)
    (hmixed : ∃ i j, flag s i ≠ flag s j) : 0 < defectCount s := by
  have hz : 0 ≤ defectCount s := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_contra! hn
  have hD : defectCount s = 0 := le_antisymm hn hz
  have hStep (i : ZMod N) : flag s (shift i 1) = flag s i := by
    have hle : defectAt s i ≤ defectCount s :=
      Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hD] at hle
    have hzero : defectAt s i = 0 := le_antisymm hle (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  obtain ⟨i,j,hij⟩ := hmixed
  let l := (j-i).val
  have ht : shift i l = j := by
    unfold shift
    rw [show (l : ZMod N) = j-i from ZMod.natCast_zmod_val (j-i)]
    abel
  have hh (k : ℕ) (_ : k < l) : flag s (shift i (k+1)) = flag s (shift i k) := by
    rw [← shift_add]
    exact hStep (shift i k)
  have he := flag_window_constant s i l hh l le_rfl
  rw [ht] at he
  exact hij he.symm

end Period
end LJStacking
