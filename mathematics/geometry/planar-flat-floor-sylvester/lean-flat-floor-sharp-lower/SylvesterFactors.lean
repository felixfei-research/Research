import SylvesterBeta
import SylvesterActualRecurrence
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Powerset

open Set MeasureTheory Finset
open scoped ENNReal BigOperators
noncomputable section
namespace SylvesterTriangle

def t (m : ℕ) : ℝ := 2^m / ((m.factorial:ℝ)*((m+1).factorial:ℝ))
theorem t_pos (m : ℕ) : 0 < t m := by unfold t; positivity

theorem assignment_count (m : ℕ) (b : Fin m → Bool) : leftN b + rightN b = m := by
  have h := Fintype.card_subtype_compl (fun i : Fin m => b i = true)
  change rightN b = Fintype.card (Fin m) - leftN b at h
  have hle : leftN b ≤ Fintype.card (Fin m) := Fintype.card_subtype_le _
  rw [Fintype.card_fin] at h hle
  omega

def boolSetEquiv (m : ℕ) : (Fin m → Bool) ≃ Finset (Fin m) where
  toFun b := Finset.univ.filter fun j => b j=true
  invFun s j := decide (j ∈ s)
  left_inv := by intro b; funext j; cases h : b j <;> simp [h]
  right_inv := by intro s; ext j; simp

theorem assignment_leftN_card (m : ℕ) (b : Fin m → Bool) :
    leftN b = (boolSetEquiv m b).card := by
  rw [show (boolSetEquiv m b) = Finset.univ.filter (fun j => b j=true) by rfl]
  exact Fintype.card_subtype (fun j : Fin m => b j=true)

theorem weighted_labels (m : ℕ) (f : ℕ → ℝ) :
    (∑ b : Fin m → Bool, f (leftN b)) = ∑ k ∈ range (m+1), (m.choose k : ℝ)*f k := by
  calc
    _ = ∑ s : Finset (Fin m), f s.card := by
      simpa [assignment_leftN_card] using (boolSetEquiv m).sum_comp (fun s => f s.card)
    _ = ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, f s.card := by
      congr 1 <;> ext s <;> simp
    _ = ∑ k ∈ range (m+1), ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f s.card := by
      rw [Finset.powerset_card_disjiUnion]
      rw [Finset.sum_disjiUnion]; simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f s.card) =
          ∑ _s ∈ (Finset.univ : Finset (Fin m)).powersetCard k, f k from
        Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])]
      simp [Finset.card_powersetCard,nsmul_eq_mul]

theorem t_beta_weight (k j : ℕ) :
    t k * t j * ((k.factorial : ℝ)*j.factorial/((k+j+1).factorial : ℝ)) =
      2^(k+j) / (((k+j+1).factorial:ℝ)*((k+1).factorial:ℝ)*((j+1).factorial:ℝ)) := by
  rw [t,t,pow_add]
  field_simp <;> ring

end SylvesterTriangle

namespace SylvesterTriangle
open scoped BigOperators
noncomputable section

def betaWeight (k j : ℕ) : ℝ :=
    t k * t j * ((k.factorial : ℝ)*j.factorial/((k+j+1).factorial : ℝ))

theorem shifted_vandermonde (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), ((m+1).choose k : ℝ)*(m+1).choose (m-k)) =
      ((2*m+2).choose m : ℝ) := by
  have hn : m+1+(m+1)=2*m+2 := by omega
  have h := Nat.add_choose_eq (m+1) (m+1) m
  rw [hn,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact_mod_cast h.symm

theorem triangle_step_scalar (m : ℕ) :
    (m+1 : ℝ) *
        (2*((m+1).factorial:ℝ)*(m.factorial:ℝ)/((2*m+2).factorial:ℝ)) *
        (∑ b : Fin m → Bool, betaWeight (leftN b) (rightN b)) = t (m+1) := by
  classical
  have hN (b : Fin m → Bool) : rightN b = m-leftN b := by have h := assignment_count m b; omega
  simp_rw [hN]
  rw [weighted_labels m (fun k => betaWeight k (m-k))]
  let C : ℝ := (2^m*(m.factorial:ℝ)) / (((m+1).factorial:ℝ)^3)
  have hTerm (k : ℕ) (hk : k ≤ m) :
      (m.choose k : ℝ)*betaWeight k (m-k) =
       C*((m+1).choose k : ℝ)*(m+1).choose (m-k) := by
    have hkadd : k+(m-k)=m := by omega
    have hk₁ : m+1-k=m-k+1 := by omega
    have hk₂ : m+1-(m-k)=k+1 := by omega
    have h₁ : (m.choose k:ℝ)*(k.factorial:ℝ)*((m-k).factorial:ℝ) = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have h₂ : ((m+1).choose k:ℝ)*(k.factorial:ℝ)*((m-k+1).factorial:ℝ) = (m+1).factorial := by
      rw [← hk₁]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k≤m+1 by omega)
    have h₃ : ((m+1).choose (m-k):ℝ)*((m-k).factorial:ℝ)*((k+1).factorial:ℝ) =
      (m+1).factorial := by
      rw [← hk₂]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show m-k≤m+1 by omega)
    unfold betaWeight
    rw [t_beta_weight,hkadd]
    dsimp [C]
    have h₁₂ := congrArg (fun x : ℝ => x*((m+1).factorial:ℝ)) h₁
    have hfac : ((m+1).factorial : ℝ) = (m+1:ℝ)*(m.factorial:ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    -- The beta weight already has the original labeling multiplicity.  Move the
    -- factorials in the two binomials and cancel.
    have e₂ : ((m+1).choose k:ℝ) = ((m+1).factorial:ℝ)/
        ((k.factorial:ℝ)*((m-k+1).factorial:ℝ)) := by field_simp; nlinarith
    have e₃ : ((m+1).choose (m-k):ℝ) = ((m+1).factorial:ℝ)/
        (((m-k).factorial:ℝ)*((k+1).factorial:ℝ)) := by field_simp; nlinarith
    rw [e₂,e₃]
    field_simp
    nlinarith
  -- left/right count weighting
  have hs : (∑ k ∈ Finset.range (m+1), (m.choose k : ℝ)*betaWeight k (m-k)) =
      C*((2*m+2).choose m : ℝ) := by
    trans ∑ k ∈ Finset.range (m+1), C*(((m+1).choose k : ℝ)*(m+1).choose (m-k))
    · apply Finset.sum_congr rfl
      intro k hk
      rw [hTerm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),mul_assoc]
    · rw [←Finset.mul_sum,shifted_vandermonde]
  rw [hs]
  have hc : ((2*m+2).choose m : ℝ) = ((2*m+2).factorial:ℝ)/
      ((m.factorial:ℝ)*((m+2).factorial:ℝ)) := by
    have he : 2*m+2-m=m+2 := by omega
    have h : (((2*m+2).choose m : ℝ)*(m.factorial:ℝ)*((m+2).factorial:ℝ)) =
        ((2*m+2).factorial:ℝ) := by
      rw [←he]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show m≤2*m+2 by omega)
    field_simp
    nlinarith
  rw [hc]
  dsimp [C,t]
  have hf : ((m+1).factorial : ℝ) = (m+1:ℝ)*(m.factorial:ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [pow_succ]
  field_simp
  rw [hf, pow_succ]; ring

end
end SylvesterTriangle
