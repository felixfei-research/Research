import XYFarPair
open Finset
noncomputable section
namespace MarginalXY

theorem comparable_profile_bound (ε : ℝ) (he : 0 ≤ ε) (m j k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (r s δ : ℝ) (hδ : |r-s| ≤ δ)
    (hr : (2:ℝ)^j ≤ r) (hr' : r ≤ (2:ℝ)^(j+1))
    (hs : (2:ℝ)^k ≤ s) (hs' : s ≤ (2:ℝ)^(k+1))
    (hjk : j ≤ k) (hk : k ≤ j+1) :
    |radialShift ε m g r-radialShift ε m g s| ≤
      ε * (g j+g (j+1)) * min 1 (δ/(2:ℝ)^j) := by
  classical
  let U := (range m).filter (fun i => j ≤ i ∧ i ≤ k)
  let b := min 1 (δ/(2:ℝ)^j)
  have hd : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hb : 0 ≤ b := le_min zero_le_one (div_nonneg hd (by positivity))
  have hi (i : ℕ) (hij : j ≤ i) :
      min 1 (|r-s|/(2:ℝ)^i) ≤ b := by
    apply min_le_min le_rfl
    exact (div_le_div_of_nonneg_right hδ (by positivity : 0 ≤ (2:ℝ)^i)).trans
      (div_le_div_of_nonneg_left hd (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij))
  have hU : U ⊆ {j,j+1} := by
    intro i hu
    have hh := (mem_filter.mp hu).2
    simp only [mem_insert,mem_singleton]
    omega
  have hsum : (∑ i ∈ U, g i) ≤ g j + g (j+1) := by
    have hh := sum_le_sum_of_subset_of_nonneg hU (f := g) (fun i _ _ => hg i)
    simpa [sum_insert (show j ∉ ({j+1}:Finset ℕ) by simp)] using hh
  refine (radial_shift_band ε he m j k g hg r s hr hr' hs hs' hjk).trans ?_
  change ε * (∑ i ∈ U, _) ≤ ε*(g j+g (j+1))*b
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ he
  calc
    _ ≤ ∑ i ∈ U, g i*b := sum_le_sum fun i hu => mul_le_mul_of_nonneg_left (hi i (mem_filter.mp hu).2.1) (hg i)
    _ = _ := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hb

theorem comparable_pair_cosh_bound (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (m j k : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (r s δ : ℝ) (hδ : |r-s| ≤ δ)
    (hr : (2:ℝ)^j ≤ r) (hr' : r ≤ (2:ℝ)^(j+1))
    (hs : (2:ℝ)^k ≤ s) (hs' : s ≤ (2:ℝ)^(k+1))
    (hjk : j ≤ k) (hk : k ≤ j+1) :
    |radialShift ε m g r-radialShift ε m g s| ≤ 1 ∧
    Real.cosh (radialShift ε m g r-radialShift ε m g s)-1 ≤
      (2*Real.exp 1)*ε^2*(g j^2+g (j+1)^2)*(δ/(2:ℝ)^j)^2 := by
  have hh := comparable_profile_bound ε he m j k g hg r s δ hδ hr hr' hs hs' hjk hk
  let z := radialShift ε m g r-radialShift ε m g s
  change |z| ≤ _ at hh
  have hg0 : 0 ≤ ε*(g j+g (j+1)) := by have := hg j; have := hg (j+1); positivity
  have hsmall : |z| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (δ/(2:ℝ)^j)) hg0
    have h2 := mul_le_mul_of_nonneg_left (show g j+g (j+1) ≤ 2 by linarith [hg' j,hg' (j+1)]) he
    linarith
  have hlin := hh.trans (mul_le_mul_of_nonneg_left
    (min_le_right (1:ℝ) (δ/(2:ℝ)^j)) hg0)
  have hn : 0 ≤ δ/(2:ℝ)^j := div_nonneg ((abs_nonneg _).trans hδ) (by positivity)
  refine ⟨hsmall, (cosh_excess_quadratic z).trans ?_⟩
  have hs1 := pow_le_pow_left₀ (abs_nonneg _) hlin 2
  have hs2 : (g j+g (j+1))^2 ≤ 2*(g j^2+g (j+1)^2) := by nlinarith [sq_nonneg (g j-g (j+1))]
  rw [sq_abs] at hs1
  calc
    _ ≤ (ε*(g j+g (j+1))*(δ/(2:ℝ)^j))^2 * Real.exp 1 :=
      mul_le_mul hs1 (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (sq_nonneg _)
    _ = (g j+g (j+1))^2 * (ε^2*(δ/(2:ℝ)^j)^2*Real.exp 1) := by ring
    _ ≤ (2*(g j^2+g (j+1)^2)) * (ε^2*(δ/(2:ℝ)^j)^2*Real.exp 1) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    _ = _ := by ring

#print axioms comparable_pair_cosh_bound
end MarginalXY
