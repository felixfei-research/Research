import XYNearPair
open Finset
noncomputable section
namespace MarginalXY

theorem comparable_bond_ring_weight (B δ K F : ℝ) (j l : ℕ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hF : 0 ≤ F) (hδ : (2:ℝ)^l ≤ δ)
    (hK' : K ≤ B/(1+δ)^4) :
    K * (δ/(2:ℝ)^j)^2 * F ≤ B * F / ((2:ℝ)^j)^2 / ((2:ℝ)^l)^2 := by
  have hd : 0 < δ := (pow_pos (by norm_num) _).trans_le hδ
  have hj : 0 < (2:ℝ)^j := by positivity
  have hl : 0 < (2:ℝ)^l := by positivity
  have hk : K*δ^2 ≤ B / ((2:ℝ)^l)^2 := by
    have hKδ : K ≤ B/δ^4 := hK'.trans
      (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hd.le (by linarith) _))
    have h₁ : K*δ^2 ≤ B/δ^2 := by
      calc
        _ ≤ B/δ^4*δ^2 := mul_le_mul_of_nonneg_right hKδ (sq_nonneg _)
        _ = _ := by field_simp
    exact h₁.trans (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hl.le hδ _))
  calc
    _ = K*δ^2 * (F/((2:ℝ)^j)^2) := by ring
    _ ≤ (B/((2:ℝ)^l)^2)*(F/((2:ℝ)^j)^2) :=
      mul_le_mul_of_nonneg_right hk (div_nonneg hF (sq_nonneg _))
    _ = _ := by ring

theorem comparable_ring_count_bridge {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (j l : ℕ)
    (hc : (S.card:ℝ) ≤ C * ((2:ℝ)^j)^2 * ((2:ℝ)^l)^2)
    (hf : ∀ p ∈ S, f p ≤ A / ((2:ℝ)^j)^2 / ((2:ℝ)^l)^2) :
    (∑ p ∈ S, f p) ≤ C*A := by
  calc
    _ ≤ ∑ _p ∈ S, A/((2:ℝ)^j)^2/((2:ℝ)^l)^2 := sum_le_sum hf
    _ = (S.card:ℝ)*(A/((2:ℝ)^j)^2/((2:ℝ)^l)^2) := by simp
    _ ≤ (C*((2:ℝ)^j)^2*((2:ℝ)^l)^2)*(A/((2:ℝ)^j)^2/((2:ℝ)^l)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

#print axioms comparable_bond_ring_weight
#print axioms comparable_ring_count_bridge
end MarginalXY
