import XYNearRing
import XYPairCount
open Finset
noncomputable section
namespace MarginalXY

theorem comparable_cell_cost {V : Type*} (P : Finset (V × V))
    (r : V → ℝ) (dist K W : V → V → ℝ)
    (ε B F : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1/2) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (m j l : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (hcount : P.card ≤ (2*(2^(j+1):ℕ)+1)^2*(2*(2^(l+1):ℕ)+1)^2)
    (hbind : ∀ p ∈ P, (2:ℝ)^j ≤ r p.1 ∧ r p.1 ≤ (2:ℝ)^(j+1) ∧
       (∃ k : ℕ, j ≤ k ∧ k ≤ j+1 ∧ (2:ℝ)^k ≤ r p.2 ∧ r p.2 ≤ (2:ℝ)^(k+1)) ∧
       |r p.1-r p.2| ≤ dist p.1 p.2 ∧ (2:ℝ)^l ≤ dist p.1 p.2 ∧
       0 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ B/(1+dist p.1 p.2)^4 ∧ 0 ≤ W p.1 p.2 ∧ W p.1 p.2 ≤ F) :
    (∑ p ∈ P, K p.1 p.2 *
      (Real.cosh (radialShift ε m g (r p.1)-radialShift ε m g (r p.2))-1) * W p.1 p.2) ≤
      625*(2*Real.exp 1)*(ε^2)*(g j^2+g (j+1)^2)*B*F := by
  let A := (2*Real.exp 1)*ε^2*(g j^2+g (j+1)^2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hcN : P.card ≤ (25*(2^j)^2)*(25*(2^l)^2) :=
    hcount.trans (Nat.mul_le_mul (dyadic_card_factor j) (dyadic_card_factor l))
  have hcR0 : (P.card:ℝ) ≤ (25*((2:ℝ)^j)^2)*(25*((2:ℝ)^l)^2) := by exact_mod_cast hcN
  have hcR : (P.card:ℝ) ≤ 625 * ((2:ℝ)^j)^2 * ((2:ℝ)^l)^2 := by
    convert hcR0 using 1 <;> ring
  calc
    _ ≤ (625:ℝ)*(A*B*F) := comparable_ring_count_bridge P _ (A*B*F) 625
      (by positivity) (by norm_num) j l hcR (fun p hp => by
        obtain ⟨hr,hr',⟨k,hjk,hk,hs,hs'⟩,hd,hl,hK,hK',hW,hW'⟩ := hbind p hp
        have hb := (comparable_pair_cosh_bound ε he he' m j k g hg hg'
          (r p.1) (r p.2) (dist p.1 p.2) hd hr hr' hs hs' hjk hk).2
        have hc := comparable_bond_ring_weight B (dist p.1 p.2) (K p.1 p.2) F j l hB hK hF hl hK'
        have hprod : K p.1 p.2 * (dist p.1 p.2/(2:ℝ)^j)^2 ≥ 0 := by positivity
        calc
          _ ≤ K p.1 p.2 * (A*(dist p.1 p.2/(2:ℝ)^j)^2) * W p.1 p.2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hK) hW
          _ = A*(K p.1 p.2*(dist p.1 p.2/(2:ℝ)^j)^2*W p.1 p.2) := by ring
          _ ≤ A*(K p.1 p.2*(dist p.1 p.2/(2:ℝ)^j)^2*F) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW' hprod) hA
          _ ≤ A*(B*F/((2:ℝ)^j)^2/((2:ℝ)^l)^2) := mul_le_mul_of_nonneg_left hc hA
          _ = _ := by ring)
    _ = _ := by unfold A; ring

#print axioms comparable_cell_cost
end MarginalXY
