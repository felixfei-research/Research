import SignedKilledSector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators
namespace RubinsteinDuke

section WalshInverse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SignedFiber (S : Finset ι) := {x : SignedState ι // occupied x = S}

noncomputable def walshCoefficient (F : SignedState ι → ℝ) : MarkWeights ι :=
  fun S J => (∑ y : SignedFiber S, F y.val * spinCharacter y.val J) / (2 : ℝ)^S.card

theorem spinCharacter_zero_outside (x : SignedState ι) (J : Finset ι)
    (h : ¬ J ⊆ occupied x) : spinCharacter x J = 0 := by
  have hn : ∃ i ∈ J, i ∉ occupied x := by simpa [Finset.subset_iff] using h
  obtain ⟨i, hi, hx⟩ := hn
  exact spinCharacter_marked_empty x i (by simpa using hx) J hi

theorem spinCharacter_product_kernel (S : Finset ι) (x y : SignedFiber S) :
    (∑ J ∈ S.powerset, spinCharacter x.val J * spinCharacter y.val J) =
      if x = y then (2 : ℝ)^S.card else 0 := by
  have hp : (∑ J ∈ S.powerset, spinCharacter x.val J * spinCharacter y.val J) =
      ∏ i ∈ S, (signValue (x.val i) * signValue (y.val i) + 1) := by
    rw [Finset.prod_add]
    simp only [spinCharacter, prod_const_one, mul_one, Finset.prod_mul_distrib]
  rw [hp]
  split_ifs with he
  · subst y
    rw [Finset.prod_eq_pow_card]
    intro i hi
    have hx : x.val i ≠ none := (mem_occupied _ _).mp (x.property.symm ▸ hi)
    cases h : x.val i with
    | none => contradiction
    | some b => cases b <;> norm_num [signValue]
  · have hxy : x.val ≠ y.val := fun h => he (Subtype.ext h)
    have hsome : ∃ i : ι, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hsome
    have him : i ∈ S := by
      by_contra hn
      have hx : x.val i = none := by
        by_contra hne
        exact hn (x.property ▸ (mem_occupied _ _).mpr hne)
      have hy : y.val i = none := by
        by_contra hne
        exact hn (y.property ▸ (mem_occupied _ _).mpr hne)
      exact hi (hx.trans hy.symm)
    apply Finset.prod_eq_zero him
    have hx : x.val i ≠ none := (mem_occupied _ _).mp (x.property.symm ▸ him)
    have hy : y.val i ≠ none := (mem_occupied _ _).mp (y.property.symm ▸ him)
    cases hx' : x.val i with
    | none => contradiction
    | some a =>
      cases hy' : y.val i with
      | none => contradiction
      | some b => cases a <;> cases b <;> simp_all [signValue]

theorem walshCoefficient_inversion_at (F : SignedState ι → ℝ) (x : SignedState ι) :
    (∑ J ∈ (occupied x).powerset, walshCoefficient F (occupied x) J * spinCharacter x J) = F x := by
  classical
  let S := occupied x
  let xS : SignedFiber S := ⟨x,rfl⟩
  change (∑ J ∈ S.powerset, walshCoefficient F S J * spinCharacter xS.val J) = F xS.val
  have hd : (2 : ℝ)^S.card ≠ 0 := by positivity
  simp only [walshCoefficient, div_mul_eq_mul_div, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_div, mul_assoc, ← Finset.mul_sum, spinCharacter_product_kernel]
  rw [Finset.sum_eq_single xS]
  · simp [hd]
  · intro y _ hne
    simp [hne]
  · simp

theorem full_signed_Walsh_reconstruction
    (F : SignedState ι → ℝ) (x : SignedState ι) :
    (∑ k ∈ Finset.range (Fintype.card ι + 1),
      walshLift k (walshCoefficient F) x) = F x := by
  classical
  simp only [walshLift]
  rw [← Finset.card_univ, ← Finset.sum_powerset]
  have hsub : (occupied x).powerset ⊆ (Finset.univ : Finset ι).powerset :=
    Finset.powerset_mono.mpr (Finset.subset_univ _)
  rw [← Finset.sum_subset hsub]
  · exact walshCoefficient_inversion_at F x
  · intro J _ hJ
    rw [Finset.mem_powerset] at hJ
    rw [spinCharacter_zero_outside x J hJ, mul_zero]

theorem signedEdge_finset_sum {α : Type*} (s : Finset α)
    (F : α → SignedState ι → ℝ) (x : SignedState ι) (i j : ι) :
    signedEdge i j (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, signedEdge i j (F k) x := by
  by_cases h : activeEdge i j (occupied x)
  · simp [signedEdge, h, Finset.sum_sub_distrib]
  · simp [signedEdge, h]

theorem signedEnd_finset_sum {α : Type*} (s : Finset α)
    (F : α → SignedState ι → ℝ) (x : SignedState ι) (d : ℝ) (i : ι) :
    signedEnd d i (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, signedEnd d i (F k) x := by
  by_cases h : i ∈ occupied x
  · simp [signedEnd, h, Finset.sum_sub_distrib]
  · simp only [signedEnd, if_neg h]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]

theorem signedGenerator_finset_sum {α : Type*} (s : Finset α) (n : ℕ)
    (F : α → SignedState (Fin (n + 1)) → ℝ) (x : SignedState (Fin (n + 1))) (d : ℝ) :
    signedGenerator n d (fun y => ∑ k ∈ s, F k y) x =
       ∑ k ∈ s, signedGenerator n d (F k) x := by
  simp_rw [signedGenerator, signedEdge_finset_sum, signedEnd_finset_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- This is an exact identity for every finite signed state, not merely
an invariant subspace calculation. -/
theorem full_signed_generator_Walsh_expansion
    (n : ℕ) (d : ℝ) (F : SignedState (Fin (n + 1)) → ℝ)
    (x : SignedState (Fin (n + 1))) :
    signedGenerator n d F x =
      ∑ k ∈ Finset.range (n + 2), walshLift k
        (markedKilledGenerator n d (walshCoefficient F)) x := by
  have he : F = fun x => ∑ k ∈ Finset.range (n + 2),
      walshLift k (walshCoefficient F) x := by
    funext x
    simpa using (full_signed_Walsh_reconstruction F x).symm
  conv_lhs => rw [he]
  rw [signedGenerator_finset_sum]
  simp_rw [zero_field_signed_generator_intertwines_killed_sector]

end WalshInverse
end RubinsteinDuke

#print axioms RubinsteinDuke.spinCharacter_product_kernel
#print axioms RubinsteinDuke.full_signed_Walsh_reconstruction
#print axioms RubinsteinDuke.full_signed_generator_Walsh_expansion
