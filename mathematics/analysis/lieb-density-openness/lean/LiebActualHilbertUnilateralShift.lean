import LiebActualHilbertLpEmbedding

/-! The manuscript's unilateral shift along a countable chain
in any infinite Hilbert basis, fixing the other basis coordinates.
It has no nonpositive real eigenvalue on a nonzero vector,
and its image has zero first-chain coordinate. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {ι : Type*}
local notation "L" => lp (fun _ : ι=>ℝ) 2

def actualChainShift (e:ℕ↪ι) (i:ι) : ι := by
  classical
  exact if h: i∈Set.range e then e (Classical.choose h+1) else i

theorem actual_chain_shift_chain (e:ℕ↪ι) (n:ℕ) : actualChainShift e (e n)=e (n+1) := by
  unfold actualChainShift
  rw [dif_pos (show e n∈Set.range e from ⟨n,rfl⟩)]
  apply congrArg e
  apply congrArg (fun k:ℕ=>k+1)
  exact e.injective (Classical.choose_spec (show e n∈Set.range e from ⟨n,rfl⟩))

theorem actual_chain_shift_outside (e:ℕ↪ι) (i:ι) (hi:i∉Set.range e) : actualChainShift e i=i := by
  classical
  exact dif_neg hi

theorem actual_chain_shift_injective (e:ℕ↪ι) : Function.Injective (actualChainShift e) := by
  intro i j h
  by_cases hi:i∈Set.range e <;> by_cases hj:j∈Set.range e
  · obtain ⟨a,rfl⟩:=hi
    obtain ⟨b,rfl⟩:=hj
    rw [actual_chain_shift_chain,actual_chain_shift_chain] at h
    exact congrArg e (Nat.add_right_cancel (e.injective h))
  · obtain ⟨a,rfl⟩:=hi
    rw [actual_chain_shift_chain,actual_chain_shift_outside e j hj] at h
    exact False.elim (hj ⟨a+1,h⟩)
  · obtain ⟨b,rfl⟩:=hj
    rw [actual_chain_shift_outside e i hi,actual_chain_shift_chain] at h
    exact False.elim (hi ⟨b+1,h.symm⟩)
  · rwa [actual_chain_shift_outside e i hi,actual_chain_shift_outside e j hj] at h

theorem actual_chain_first_not_range (e:ℕ↪ι) : e 0∉Set.range (actualChainShift e) := by
  rintro ⟨i,hi⟩
  by_cases h:i∈Set.range e
  · obtain ⟨n,rfl⟩:=h
    rw [actual_chain_shift_chain] at hi
    have hh:=e.injective hi
    omega
  · rw [actual_chain_shift_outside e i h] at hi
    exact h ⟨0,hi.symm⟩

def actualLpChainShift (e:ℕ↪ι) : L→ₗᵢ[ℝ] L :=
  actualLpExtendIsometry (actualChainShift e) (actual_chain_shift_injective e)

theorem actual_lp_chain_shift_first (e:ℕ↪ι) (v:L) : actualLpChainShift e v (e 0)=0 :=
  actual_lp_extend_outside _ _ _ (actual_chain_first_not_range e)

theorem actual_lp_chain_shift_succ (e:ℕ↪ι) (v:L) (n:ℕ) : actualLpChainShift e v (e (n+1))=v (e n) := by
  change actualLpExtendValue (actualChainShift e) v (e (n+1))=_
  rw [←actual_chain_shift_chain e n,actual_lp_extend_image _ (actual_chain_shift_injective e)]

theorem actual_lp_chain_shift_other (e:ℕ↪ι) (v:L) (i:ι) (hi:i∉Set.range e) : actualLpChainShift e v i=v i := by
  change actualLpExtendValue (actualChainShift e) v i=_
  have h:=actual_lp_extend_image _ (actual_chain_shift_injective e) v i
  rwa [actual_chain_shift_outside e i hi] at h

theorem actual_lp_chain_shift_nonpositive_eigen (e:ℕ↪ι) (v:L) (a:ℝ) (ha:a≤0)
    (h:actualLpChainShift e v=a • v) : v=0 := by
  by_cases ha0:a=0
  · have he :(actualLpChainShift e) v=actualLpChainShift e 0 := by rw [h,ha0,zero_smul,map_zero]
    exact (actualLpChainShift e).injective he
  have hEq i : actualLpChainShift e v i=a*v i := by rw [h,lp.coeFn_smul,Pi.smul_apply]; rfl
  have hChain : ∀ n,v (e n)=0 := by
    intro n
    induction n with
    | zero =>
      have h0:=hEq (e 0)
      rw [actual_lp_chain_shift_first] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left ha0
    | succ n ih =>
      have hh:=hEq (e (n+1))
      rw [actual_lp_chain_shift_succ,ih] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left ha0
  apply lp.ext
  funext i
  change v i=0
  by_cases hi:i∈Set.range e
  · obtain ⟨n,rfl⟩:=hi; exact hChain n
  · have hh:=hEq i
    rw [actual_lp_chain_shift_other e v i hi] at hh
    have hh' : (1-a)*v i=0 := by linarith only [hh]
    exact (mul_eq_zero.mp hh').resolve_left (by linarith)

#print axioms actual_chain_shift_chain
#print axioms actual_chain_shift_outside
#print axioms actual_chain_shift_injective
#print axioms actual_chain_first_not_range
#print axioms actual_lp_chain_shift_first
#print axioms actual_lp_chain_shift_succ
#print axioms actual_lp_chain_shift_other
#print axioms actual_lp_chain_shift_nonpositive_eigen
end LiebFiniteSpinSewing
