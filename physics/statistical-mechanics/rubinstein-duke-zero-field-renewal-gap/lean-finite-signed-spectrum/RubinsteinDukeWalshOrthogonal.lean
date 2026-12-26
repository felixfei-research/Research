import RubinsteinDukeWalshInverse
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section WalshOrthogonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fiberSignsEquiv (S : Finset ι) : SignedFiber S ≃ (S → Bool) where
  toFun x i := (x.val i.val).getD false
  invFun s := ⟨fun i => if hi : i ∈ S then some (s ⟨i,hi⟩) else none, by
    ext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · have hn : x.val i ≠ none := (mem_occupied _ _).mp (x.property.symm ▸ hi)
      cases h : x.val i with
      | none => contradiction
      | some b => simp [hi,h]
    · have hn : x.val i = none := by
        by_contra h
        exact hi (x.property ▸ (mem_occupied _ _).mpr h)
      simp [hi,hn]
  right_inv s := by
    funext i
    simp [i.property]

theorem card_signedFiber (S : Finset ι) : Fintype.card (SignedFiber S) = 2^S.card := by
  rw [Fintype.card_congr (fiberSignsEquiv S), Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

def flipAt (i : ι) (x : SignedState ι) : SignedState ι :=
  Function.update x i ((x i).map Bool.not)

theorem occupied_flipAt (i : ι) (x : SignedState ι) :
    occupied (flipAt i x) = occupied x := by
  ext j
  by_cases he : j = i
  · subst j
    cases h : x i <;> simp [flipAt,h]
  · simp [flipAt, Function.update_of_ne he]

omit [Fintype ι] in
theorem flipAt_involutive (i : ι) : Function.Involutive (flipAt i : SignedState ι → SignedState ι) := by
  intro x
  funext j
  by_cases he : j = i
  · subst j
    cases h : x i <;> simp [flipAt,h]
  · simp [flipAt, Function.update_of_ne he]

def fiberFlip (S : Finset ι) (i : ι) : SignedFiber S ≃ SignedFiber S where
  toFun x := ⟨flipAt i x.val, (occupied_flipAt i x.val).trans x.property⟩
  invFun x := ⟨flipAt i x.val, (occupied_flipAt i x.val).trans x.property⟩
  left_inv x := Subtype.ext (flipAt_involutive i x.val)
  right_inv x := Subtype.ext (flipAt_involutive i x.val)

theorem spinCharacter_flipAt (i : ι) (x : SignedState ι) (J : Finset ι) :
    spinCharacter (flipAt i x) J = if i ∈ J then -spinCharacter x J else spinCharacter x J := by
  by_cases hi : i ∈ J
  · rw [if_pos hi, flipAt, spinCharacter_marked_update x i _ J hi]
    have h := (Finset.mul_prod_erase J (fun j => signValue (x j)) hi).symm
    change signValue ((x i).map Bool.not) * spinCharacter x (J.erase i) = -spinCharacter x J
    rw [show spinCharacter x J = signValue (x i) * spinCharacter x (J.erase i) from h]
    cases hx : x i with
    | none => simp [signValue]
    | some b => cases b <;> simp [signValue]
  · simp [flipAt, spinCharacter_unmarked_update x i _ J hi, hi]

omit [DecidableEq ι] in
theorem spinCharacter_square_on_fiber (S : Finset ι) (x : SignedFiber S)
    (J : Finset ι) (hJ : J ⊆ S) : spinCharacter x.val J * spinCharacter x.val J = 1 := by
  unfold spinCharacter
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  have hn : x.val i ≠ none := (mem_occupied _ _).mp (x.property.symm ▸ hJ hi)
  cases h : x.val i with
  | none => contradiction
  | some b => cases b <;> norm_num [signValue]

theorem actual_walsh_conditional_orthogonality (S J K : Finset ι)
    (hJ : J ⊆ S) (hK : K ⊆ S) :
    (∑ x : SignedFiber S, spinCharacter x.val J * spinCharacter x.val K) =
      if J = K then (2 : ℝ)^S.card else 0 := by
  classical
  split_ifs with h
  · subst K
    simp_rw [spinCharacter_square_on_fiber S _ J hJ]
    rw [Finset.sum_const, Finset.card_univ, card_signedFiber]
    simp
  · have hd : ∃ i, (i ∈ J ∧ i ∉ K) ∨ (i ∈ K ∧ i ∉ J) := by
      by_contra! hn
      apply h
      ext i
      exact ⟨fun hi => (hn i).1 hi, fun hi => (hn i).2 hi⟩
    obtain ⟨i,hi⟩ := hd
    let f : SignedFiber S → ℝ := fun x => spinCharacter x.val J * spinCharacter x.val K
    have hflip : (∑ x, f (fiberFlip S i x)) = ∑ x, f x := (fiberFlip S i).sum_comp f
    have hneg (x : SignedFiber S) : f (fiberFlip S i x) = -f x := by
      change spinCharacter (flipAt i x.val) J * spinCharacter (flipAt i x.val) K =
        -(spinCharacter x.val J * spinCharacter x.val K)
      rw [spinCharacter_flipAt, spinCharacter_flipAt]
      rcases hi with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2]
    simp_rw [hneg, Finset.sum_neg_distrib] at hflip
    change (∑ x, f x) = 0
    have hh : (2 : ℝ) * (∑ x, f x) = 0 := by
      rw [two_mul]
      calc
        _ = -(∑ x, f x) + ∑ x, f x := congrArg (fun r : ℝ => r + ∑ x, f x) hflip.symm
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem walshLift_restrict_actual_marks (S : Finset ι) (x : SignedFiber S)
    (k : ℕ) (f : MarkWeights ι) :
    walshLift k f x.val = ∑ J ∈ S.powersetCard k, f S J * spinCharacter x.val J := by
  unfold walshLift
  rw [x.property]
  rw [Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ S))]
  intro J _ hJ
  have hns : ¬ J ⊆ S := by
    intro hs
    apply hJ
    rename_i hU
    exact mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp hU).2⟩
  rw [spinCharacter_zero_outside x.val J (by simpa [x.property] using hns),mul_zero]

theorem actual_walsh_coefficient_inverse (k : ℕ) (f : MarkWeights ι)
    (S J : Finset ι) (hJ : J ⊆ S) :
    walshCoefficient (walshLift k f) S J = if J.card = k then f S J else 0 := by
  classical
  have hd : (2 : ℝ)^S.card ≠ 0 := by positivity
  unfold walshCoefficient
  simp_rw [walshLift_restrict_actual_marks S, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hs : (∑ K ∈ S.powersetCard k,
      f S K * ∑ y : SignedFiber S, spinCharacter y.val K * spinCharacter y.val J) =
      ∑ K ∈ S.powersetCard k, if K = J then f S K * (2 : ℝ)^S.card else 0 := by
    apply Finset.sum_congr rfl
    intro K hK
    rw [actual_walsh_conditional_orthogonality S K J (mem_powersetCard.mp hK).1 hJ]
    by_cases he : K = J <;> simp [he]
  rw [hs, Finset.sum_ite_eq']
  by_cases hk : J.card = k
  · have hm : J ∈ S.powersetCard k := mem_powersetCard.mpr ⟨hJ,hk⟩
    simp [hm,hk,hd]
  · have hm : J ∉ S.powersetCard k := fun hm => hk (mem_powersetCard.mp hm).2
    simp [hm,hk]

end WalshOrthogonal
end RubinsteinDuke

#print axioms RubinsteinDuke.card_signedFiber
#print axioms RubinsteinDuke.actual_walsh_conditional_orthogonality
#print axioms RubinsteinDuke.actual_walsh_coefficient_inverse
