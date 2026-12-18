import GWFringeEstimate

open scoped BigOperators ENNReal
open Finset
noncomputable section
namespace GWCover
open GWFringe

def rewardMass {n : ℕ} (p : ℕ→ℝ≥0∞)
    (f : (m : Fin (n+1)) → (Fin (m.val+1)→ℕ)→ℝ≥0∞) (m : Fin (n+1)) : ℝ≥0∞ :=
  weighted p (restrictWord (fun x => Total x ∧ GoodWord x) (f m))

def paddedReward {n : ℕ} (p : ℕ→ℝ≥0∞)
    (f : (m : Fin (n+1)) → (Fin (m.val+1)→ℕ)→ℝ≥0∞) (m : ℕ) : ℝ :=
  if h : 1≤m ∧ m≤n+1 then (rewardMass p f ⟨m-1,by omega⟩).toReal else 0

theorem conditioned_word_fringe_growth {n r : ℕ} (p : ℕ→ℝ≥0∞)
    (f : (m : Fin (n+1)) → (Fin (m.val+1)→ℕ)→ℝ≥0∞)
    (hr : 1≤r) (hrn : r*r≤n+1)
    (hf : ∀ m,rewardMass p f m < ⊤) (hb : ∀ k,balancedMass p k<⊤)
    {A B C : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hRatio : ∀ m≤n+1, (balancedMass p (n+1-m)).toReal / (totalMass (n:=n) p).toReal ≤
      A*Real.sqrt (n+1:ℕ) / Real.sqrt ((n+1-m:ℕ)+1:ℝ))
    (hSize : ∀ m : Fin (n+1), (rewardMass p f m).toReal
      ≤ B/((m.val+1:ℕ)*Real.sqrt (m.val+1:ℕ)))
    (hSurv : (∑ m : Fin (n+1), (rewardMass p f m).toReal)≤C/r) :
    (conditionedFringeExpectation p (fun x=>∑ m, headRewardAt m (f m) x)).toReal ≤
      (2*A*C+16*A*B)*(n+1:ℕ)/r := by
  let R := fun m=> (balancedMass p (n+1-m)).toReal / (totalMass (n:=n) p).toReal
  have hPad (m : ℕ) (hm : m<n+1) :
      paddedReward p f (m+1)=(rewardMass p f ⟨m,hm⟩).toReal := by
    unfold paddedReward
    have hx : 1≤m+1 ∧ m+1≤n+1 := ⟨by omega,by omega⟩
    rw [dif_pos hx]
    simp
  have hSumBi (G : ℕ→ℝ) (H : Fin (n+1)→ℝ)
      (h : ∀ m : Fin (n+1), G m.val=H m) :
      (∑ m∈range (n+1),G m) = ∑ m : Fin (n+1),H m := by
    refine Finset.sum_bij (fun m hm=>⟨m,Finset.mem_range.mp hm⟩)
      (fun _ _=>Finset.mem_univ _) (fun _ _ _ _ he=>congrArg Fin.val he)
      (fun z _=>⟨z.val,Finset.mem_range.mpr z.isLt,Fin.ext rfl⟩)
      (fun m hm=>h ⟨m,Finset.mem_range.mp hm⟩)
  have hsE : (∑ m∈range (n+1+1), paddedReward p f m) =
      ∑ m : Fin (n+1), (rewardMass p f m).toReal := by
    rw [Finset.sum_range_succ']
    simp only [show paddedReward p f 0=0 by simp [paddedReward],add_zero]
    exact hSumBi _ _ (fun m=>hPad m m.isLt)
  have hGrowth := conditioned_fringe_growth (n+1) r (by omega) hr hrn
    (paddedReward p f) R (fun m=>by unfold paddedReward; split <;> positivity)
    (fun m=>by unfold R; positivity) hA hB hC hRatio ?_ (hsE.trans_le hSurv)
  · rw [conditioned_fringe_sum_identity,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_mul]
      rw [mul_div_assoc,Finset.sum_div]
      have hEq : (∑ m∈range (n+1+1), paddedReward p f m*R m) =
          ∑ m : Fin (n+1), (rewardMass p f m).toReal *
            (balancedMass p (n-m.val)).toReal / (totalMass (n:=n) p).toReal := by
        rw [Finset.sum_range_succ']
        simp only [show paddedReward p f 0=0 by simp [paddedReward],zero_mul,add_zero]
        apply hSumBi
        intro m
        rw [hPad m m.isLt]
        change _ * ((balancedMass p (n+1-(m.val+1))).toReal / _) = _
        rw [Nat.add_sub_add_right]
        ring
      rw [hEq] at hGrowth
      simpa only [GWCover.rewardMass, Nat.cast_add, Nat.cast_one, ENNReal.toReal_add,
        ENNReal.natCast_ne_top, ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one]
        using hGrowth
    · intro m _
      exact (ENNReal.mul_lt_top (hf m) (hb _)).ne
  · intro m hm
    unfold paddedReward
    split
    · rename_i h
      have hs := hSize ⟨m-1,by omega⟩
      simpa only [show m-1+1=m by omega] using hs
    · positivity

#print axioms conditioned_word_fringe_growth
end GWCover
