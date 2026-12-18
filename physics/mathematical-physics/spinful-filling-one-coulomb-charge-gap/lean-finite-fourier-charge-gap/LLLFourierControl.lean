import LLLCoulombWeights
import LLLAliasBound
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators
namespace LLLCharge
noncomputable section

def aliasRadius (L x y : ℝ) (k : ℤ×ℤ) : ℝ :=
  Real.sqrt ((x+(k.1:ℝ)*L)^2 + (y+(k.2:ℝ)*L)^2)

theorem uniform_actual_weighted_alias {r : ℝ} (hr : 0<r) (hr' : r<1) :
    ∃ C : ℝ, ∀ L x y : ℝ, 1≤L → |x|≤L/2 → |y|≤L/2 →
      let f : ℤ×ℤ → ℝ := fun k => (gaussianWeight r (aliasRadius L x y k))^2 /
        coulombWeight (aliasRadius L x y k)
      Summable f ∧ (∑' k, f k) ≤ C := by
  let c := r/(1-r)
  have hc : 0<c := div_pos hr (sub_pos.mpr hr')
  obtain ⟨G, hG, hbound⟩ := alias_finite_rect_uniform (show 0<c/2 by positivity)
  let K : ℝ := (1-r)⁻¹^2/(2*Real.pi)
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K*(1+1/c)*G, ?_⟩
  intro L x y hL hx hy f
  let g : ℤ×ℤ → ℝ := fun k =>
    Real.exp (-(c/2)*((x+(k.1:ℝ)*L)^2+(y+(k.2:ℝ)*L)^2))
  have hKg : 0 ≤ K*(1+1/c) := by positivity
  have hf (k : ℤ×ℤ) : 0≤f k := by
    dsimp [f, coulombWeight, aliasRadius]
    positivity
  have hp (k : ℤ×ℤ) : f k ≤ K*(1+1/c)*g k := by
    let q := aliasRadius L x y k
    have hq : 0≤q := Real.sqrt_nonneg _
    have hq2 : q^2 = (x+(k.1:ℝ)*L)^2+(y+(k.2:ℝ)*L)^2 :=
      Real.sq_sqrt (by positivity)
    by_cases hz : q = 0
    · change (gaussianWeight r q)^2/coulombWeight q ≤ _
      rw [hz]
      simp only [coulombWeight, div_zero, zero_mul]
      exact mul_nonneg hKg (Real.exp_pos _).le
    · change (gaussianWeight r q)^2/coulombWeight q ≤ _
      rw [precise_coulomb_weight_ratio hr hr' (lt_of_le_of_ne hq (Ne.symm hz))]
      have H := mul_le_mul_of_nonneg_left (radial_weight_absorb hc hq) hK
      convert H using 1
      · dsimp [K,c]
        ring
      · unfold g
        rw [← hq2]
        ring
  have hsum (S : Finset (ℤ×ℤ)) : (∑ k ∈ S, f k) ≤ K*(1+1/c)*G := by
    have hin : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := by
      intro k hk
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hk⟩
    calc
      _ ≤ ∑ k ∈ (S.image Prod.fst) ×ˢ (S.image Prod.snd), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hin (fun k _ _ => hf k)
      _ ≤ ∑ k ∈ (S.image Prod.fst) ×ˢ (S.image Prod.snd), K*(1+1/c)*g k :=
        Finset.sum_le_sum (fun k _ => hp k)
      _ = K*(1+1/c) * (∑ k ∈ (S.image Prod.fst) ×ˢ (S.image Prod.snd), g k) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hKg
        rw [Finset.sum_product]
        exact hbound L x y hL hx hy _ _
  have hs := summable_of_sum_le hf hsum
  exact ⟨hs, hs.tsum_le_of_sum_le hsum⟩

#print axioms uniform_actual_weighted_alias
end
end LLLCharge
