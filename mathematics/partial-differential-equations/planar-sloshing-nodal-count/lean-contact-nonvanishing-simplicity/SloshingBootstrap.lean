import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SloshingContact

noncomputable def gainExponent (θ γ : ℝ) : ℝ := min (1/2) (γ + θ/2)

theorem bootstrap_exponents (θ γ : ℝ) (ht : 0 < θ)
    (hg : 0 < γ) (hhalf : γ ≤ 1/2) :
    let γ' := gainExponent θ γ
    let r := (1-γ')⁻¹
    0 < γ' ∧ γ' ≤ 1/2 ∧ γ' < θ + γ ∧
    1 < r ∧ r ≤ 2 ∧ 1 - 1/r = γ' ∧ -1 < (θ+γ-1)*r := by
  dsimp only
  have hp : 0 < gainExponent θ γ := by
    unfold gainExponent
    exact lt_min (by norm_num) (by linarith)
  have hle : gainExponent θ γ ≤ 1 / 2 := min_le_left _ _
  have hlt : gainExponent θ γ < θ + γ :=
    (min_le_right _ _).trans_lt (by linarith)
  have hd : 0 < 1 - gainExponent θ γ := by linarith
  refine ⟨hp, hle, hlt, ?_, ?_, ?_, ?_⟩
  · rw [← one_div, lt_div_iff₀ hd]
    linarith
  · rw [← one_div, div_le_iff₀ hd]
    linarith
  · simp
  · rw [← div_eq_mul_inv, lt_div_iff₀ hd]
    linarith

theorem finite_bootstrap_schedule (θ γ : ℝ) (ht : 0 < θ)
    (hg : 0 < γ) (hhalf : γ ≤ 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, Nat.rec (motive := fun _ => ℝ) γ (fun _ x => gainExponent θ x) n = 1/2 := by
  let s := fun n : ℕ => Nat.rec (motive := fun _ => ℝ) γ (fun _ x => gainExponent θ x) n
  have hs : ∀ n, s n = min (1/2 : ℝ) (γ + n * (θ/2)) := by
    intro n
    induction n with
    | zero => simpa [s] using (min_eq_right hhalf).symm
    | succ n ih =>
      change gainExponent θ (s n) = _
      rw [ih]
      unfold gainExponent
      push_cast
      by_cases hh : γ + (n : ℝ) * (θ/2) ≤ 1/2
      · rw [min_eq_right hh]
        congr 1
        ring
      · rw [min_eq_left (le_of_not_ge hh), min_eq_left (by linarith)]
        symm
        apply min_eq_left
        nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((1/2 - γ)/(θ/2))
  refine ⟨N,fun n hn => ?_⟩
  change s n = _
  rw [hs, min_eq_left]
  have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hN' := (div_lt_iff₀ (by positivity : 0 < θ/2)).1 hN
  nlinarith

end SloshingContact
