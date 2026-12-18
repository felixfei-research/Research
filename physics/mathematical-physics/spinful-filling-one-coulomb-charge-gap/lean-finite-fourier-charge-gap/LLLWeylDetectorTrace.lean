import LLLWeylModes
import LLLWeightedDetector
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem magneticWeyl_trace {n : ℕ} (j k : Fin (n+1)) :
    Matrix.trace (magneticWeyl j k) =
      if j=0 ∧ k=0 then (n+1 : ℂ) else 0 := by
  classical
  unfold Matrix.trace magneticWeyl
  by_cases hk : k=0
  · subst k
    simp only [add_zero, if_true, and_true]
    simpa only [Matrix.diag_apply, char, ← pow_mul, mul_comm] using clock_sum j
  · have H (l : Fin (n+1)) : l ≠ l+k := fun h => hk (add_left_cancel (h.symm.trans (add_zero l).symm))
    simp [H,hk,Matrix.diag_apply]

theorem modePhase_conj_mul {n : ℕ} (j k j' k' s t : Fin (n+1)) :
    (starRingEnd ℂ) (modePhase j k s t) * modePhase j' k' s t =
      modePhase (j'-j) (k'-k) s t := by
  unfold modePhase
  simp only [map_mul,map_pow,conj_char,neg_neg]
  have h₁ : -(k'-k) = k + -k' := by abel
  have cs (b d : Fin (n+1)) : char b ^ d.val = char d ^ b.val := by
    simp only [char, ← pow_mul, mul_comm]
  rw [cs (-t) j, cs t j', cs t (j'-j)]
  have hn : char j ^ (-t).val = char (-j) ^ t.val := by
    rw [← conj_char]
    have H : (starRingEnd ℂ) (char j ^ t.val) = char j ^ (-t).val := by
      rw [cs j t, map_pow, conj_char, cs (-t) j]
    rw [← H, map_pow]
  rw [hn, h₁, sub_eq_add_neg, char_add, char_add, mul_pow, mul_pow]
  ring

theorem modePhase_orthogonality {n : ℕ} (j k j' k' : Fin (n+1)) :
    (∑ s : Fin (n+1), ∑ t : Fin (n+1),
      (starRingEnd ℂ) (modePhase j k s t) * modePhase j' k' s t) =
      if j=j' ∧ k=k' then (n+1 : ℂ)^2 else 0 := by
  classical
  have cs (b d : Fin (n+1)) : char b ^ d.val = char d ^ b.val := by
    simp only [char, ← pow_mul, mul_comm]
  simp_rw [modePhase_conj_mul]
  unfold modePhase
  simp_rw [cs _ (j'-j), ← Finset.mul_sum, clock_sum]
  by_cases hj : j=j'
  · subst j'
    simp only [sub_self, if_true,true_and, ← Finset.sum_mul,clock_sum]
    by_cases hk : k=k'
    · simp [hk,pow_two]
    · have h : -(k'-k) ≠ 0 := by simpa [sub_eq_zero,eq_comm] using hk
      simp [sub_ne_zero.mpr hk,hk]
  · have h : j'-j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    simp [h,hj]

/-- The scalar term subtracted from the lifted detector is its genuine trace. -/
theorem folded_centered_detector {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : Fin (n+1) → Fin (n+1) → ℂ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hA : A = ∑ j : Fin (n+1), ∑ k : Fin (n+1), c j k • magneticWeyl j k)
    (ψ : (I → Fin (n+1)) → ℂ) (x : I → Fin (n+1)) :
    dGamma (c 0 0 • magneticWeyl 0 0) ψ x - A.trace * ψ x =
      (A.trace * ((Fintype.card I : ℂ)/(n+1)-1)) * ψ x := by
  have htr : A.trace = c 0 0*(n+1) := by
    rw [hA]
    simp [Matrix.trace_sum,Matrix.trace_smul,magneticWeyl_trace,ite_and]
  have hI : magneticWeyl (0 : Fin (n+1)) 0 = 1 := by
    ext i j
    simp [magneticWeyl,Matrix.one_apply,eq_comm]
  rw [hI, ← Matrix.diagonal_one]
  have Hd : c 0 0 • Matrix.diagonal (fun _ : Fin (n+1) => (1:ℂ)) =
      Matrix.diagonal (fun _ : Fin (n+1) => c 0 0) := by
    ext i j
    by_cases h : i=j <;> simp [h,Matrix.diagonal_apply]
  rw [Hd,dGamma_diagonal,htr]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hN : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

#print axioms magneticWeyl_trace
#print axioms modePhase_orthogonality
#print axioms folded_centered_detector
end
end LLLCharge
