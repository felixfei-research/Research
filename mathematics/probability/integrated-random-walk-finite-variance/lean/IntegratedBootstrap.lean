import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace IntegratedBootstrap
open scoped BigOperators

noncomputable def ratio (θ : ℝ) : ℝ := (2:ℝ)^(-(3/4-2*θ))

theorem ratio_bounds (θ : ℝ) (h : θ < 3/8) : 0 < ratio θ ∧ ratio θ < 1 := by
  unfold ratio
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

theorem geometric_budget (r : ℝ) (hr : 0 ≤ r) (hlt : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, r^j) ≤ 1/(1-r) := by
  have he : (1-r)*(∑ j ∈ Finset.range N, r^j) = 1-r^N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, mul_add, ih]
      ring
  rw [le_div_iff₀ (sub_pos.mpr hlt), mul_comm, he]
  linarith [pow_nonneg hr N]

theorem dyadic_products (θ : ℝ) (h : θ < 3/8) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      (2:ℝ)^((j:ℝ)/4) * (2:ℝ)^(-(j:ℝ)*(1-2*θ))) ≤ 1/(1-ratio θ) := by
  apply le_trans _ (geometric_budget _ (ratio_bounds θ h).1.le (ratio_bounds θ h).2 N)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  unfold ratio
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem finite_absorption (N : ℕ) (S J : ℕ → ℝ) (B C D ε M : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hd : C*ε ≤ 1/4)
    (attain : ∃ j ≤ N, S j = M)
    (moment : ∀ j ≤ N, J j ≤ D+ε*M)
    (cases_bound : ∀ j ≤ N, S j ≤ B ∨ S j ≤ C*J j+M/4) :
    M ≤ max B (2*C*D) := by
  obtain ⟨j,hj,he⟩ := attain
  rcases cases_bound j hj with hb | hb
  · exact le_trans (he ▸ hb) (le_max_left _ _)
  · have h1 := mul_le_mul_of_nonneg_left (moment j hj) hC
    have h2 := mul_le_mul_of_nonneg_right hd hM
    rw [he] at hb
    have hm : M ≤ 2*C*D := by nlinarith
    exact le_trans hm (le_max_right _ _)
theorem normalized_survival_closure (N : ℕ) (p J : ℕ → ℝ)
    (B C D ε : ℝ) (hp : ∀ j ≤ N, 0 ≤ p j) (hC : 0 ≤ C)
    (hd : C*ε ≤ 1/4)
    (moment : ∀ m ≤ N, (∀ j ≤ N, (1+(j:ℝ))^(1/4:ℝ)*p j ≤
      (1+(m:ℝ))^(1/4:ℝ)*p m) → ∀ j ≤ N,
      J j ≤ D + ε*((1+(m:ℝ))^(1/4:ℝ)*p m))
    (cases_bound : ∀ m ≤ N, (∀ j ≤ N, (1+(j:ℝ))^(1/4:ℝ)*p j ≤
      (1+(m:ℝ))^(1/4:ℝ)*p m) → ∀ j ≤ N,
      (1+(j:ℝ))^(1/4:ℝ)*p j ≤ B ∨
       (1+(j:ℝ))^(1/4:ℝ)*p j ≤ C*J j + ((1+(m:ℝ))^(1/4:ℝ)*p m)/4) :
    ∀ j ≤ N, (1+(j:ℝ))^(1/4:ℝ)*p j ≤ max B (2*C*D) := by
  let S := fun j : ℕ => (1+(j:ℝ))^(1/4:ℝ)*p j
  have hne : (Finset.range (N+1)).Nonempty := ⟨0,by simp⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ S hne
  have hmem (j : ℕ) : j ∈ Finset.range (N+1) ↔ j ≤ N := by simp [Nat.lt_succ_iff]
  have hm' := (hmem _).mp hm
  have hb (j : ℕ) (hj : j ≤ N) : S j ≤ S m := hmax j ((hmem _).mpr hj)
  have hnon : 0 ≤ S m := by dsimp [S]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (hp m hm')
  have hfin := finite_absorption N S J B C D ε (S m) hC hnon hd
    ⟨m,hm',rfl⟩ (moment m hm' hb) (cases_bound m hm' hb)
  intro j hj
  exact (hb j hj).trans hfin
#print axioms normalized_survival_closure
#print axioms ratio_bounds
#print axioms geometric_budget
#print axioms dyadic_products
#print axioms finite_absorption
end IntegratedBootstrap
