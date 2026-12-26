import RubinsteinDukeWalshOrthogonal

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section WalshSpectrum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem walshCoefficient_finset_sum {α : Type*} (s : Finset α)
    (F : α → SignedState ι → ℝ) (S J : Finset ι) :
    walshCoefficient (fun x => ∑ k ∈ s, F k x) S J =
      ∑ k ∈ s, walshCoefficient (F k) S J := by
  simp only [walshCoefficient, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]

theorem walshCoefficient_scale (a : ℝ) (F : SignedState ι → ℝ) (S J : Finset ι) :
    walshCoefficient (fun x => a * F x) S J = a * walshCoefficient F S J := by
  simp only [walshCoefficient, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem actual_generator_coefficient_intertwining (n : ℕ) (d : ℝ)
    (F : SignedState (Fin (n + 1)) → ℝ) (S J : Finset (Fin (n + 1))) (hJ : J ⊆ S) :
    walshCoefficient (signedGenerator n d F) S J =
      markedKilledGenerator n d (walshCoefficient F) S J := by
  classical
  have he : signedGenerator n d F = fun x => ∑ k ∈ Finset.range (n + 2),
      walshLift k (markedKilledGenerator n d (walshCoefficient F)) x :=
    funext (full_signed_generator_Walsh_expansion n d F)
  rw [he, walshCoefficient_finset_sum]
  simp_rw [actual_walsh_coefficient_inverse _ _ S J hJ]
  rw [Finset.sum_ite_eq]
  have hj : J.card ≤ n + 1 := by simpa using (Finset.card_le_univ J)
  have hm : J.card ∈ Finset.range (n + 2) := mem_range.mpr (Nat.lt_succ_of_le hj)
  simp [hm]

theorem nonzero_signed_has_nonzero_walsh_coefficient
    (F : SignedState ι → ℝ) (h : ∃ x, F x ≠ 0) :
    ∃ S J : Finset ι, J ⊆ S ∧ walshCoefficient F S J ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := h
  have hInv := walshCoefficient_inversion_at F x
  by_contra! hzero
  have he : ∑ J ∈ (occupied x).powerset,
      walshCoefficient F (occupied x) J * spinCharacter x J = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    rw [hzero (occupied x) J (mem_powerset.mp hJ), zero_mul]
  exact hx (hInv.symm.trans he)

/-- The actual eigenvalue sets agree, with every valid occupied-mark sector
taken into account. No extraneous coefficients at unoccupied marks are used. -/
theorem exact_signed_eigenvalue_iff_occupied_mark_sector (n : ℕ) (d lam : ℝ) :
    (∃ F : SignedState (Fin (n + 1)) → ℝ, (∃ x, F x ≠ 0) ∧
      ∀ x, signedGenerator n d F x = -lam * F x) ↔
    (∃ k : ℕ, k ≤ n + 1 ∧ ∃ f : MarkWeights (Fin (n + 1)),
      (∃ S J, J ⊆ S ∧ J.card = k ∧ f S J ≠ 0) ∧
      ∀ S J, J ⊆ S → J.card = k →
        markedKilledGenerator n d f S J = -lam * f S J) := by
  constructor
  · rintro ⟨F,hFnz,hEigen⟩
    obtain ⟨S,J,hJ,hF⟩ := nonzero_signed_has_nonzero_walsh_coefficient F hFnz
    refine ⟨J.card, ?_, walshCoefficient F, ⟨S,J,hJ,rfl,hF⟩, ?_⟩
    · simpa using (Finset.card_le_univ J)
    · intro S' J' hJ' _
      rw [← actual_generator_coefficient_intertwining n d F S' J' hJ']
      have hEq : signedGenerator n d F = fun x => -lam * F x := funext hEigen
      rw [hEq, walshCoefficient_scale]
  · rintro ⟨k,_,f,⟨S,J,hJ,hcard,hf⟩,hEigen⟩
    refine ⟨walshLift k f, ?_, ?_⟩
    · by_contra! hz
      have hc := actual_walsh_coefficient_inverse k f S J hJ
      rw [if_pos hcard] at hc
      have h0 : walshCoefficient (walshLift k f) S J = 0 := by
        simp [walshCoefficient, hz]
      exact hf (hc.symm.trans h0)
    · intro x
      rw [zero_field_signed_generator_intertwines_killed_sector]
      simp only [walshLift, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J' hJ'
      by_cases hS : J' ⊆ occupied x
      · rw [hEigen (occupied x) J' hS (mem_powersetCard.mp hJ').2, mul_assoc]
      · rw [spinCharacter_zero_outside x J' hS, mul_zero, mul_zero, mul_zero]

end WalshSpectrum
end RubinsteinDuke

#print axioms RubinsteinDuke.actual_generator_coefficient_intertwining
#print axioms RubinsteinDuke.exact_signed_eigenvalue_iff_occupied_mark_sector
