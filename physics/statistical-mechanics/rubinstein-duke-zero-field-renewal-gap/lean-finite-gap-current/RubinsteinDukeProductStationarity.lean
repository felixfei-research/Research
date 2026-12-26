import RubinsteinDukeBracketMean

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def unmarkedEquiv (ι : Type*) [DecidableEq ι] : Finset ι ≃ ValidMarks ι 0 :=
  Equiv.ofBijective unmarkedState
    ⟨(fun _ _ h => congrArg (fun p : ValidMarks ι 0 => p.val.1) h),unmarkedState_surjective⟩

theorem rd_product_weight_normalized_actual (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset (Fin (n+1))) :
    rdProductWeight (occDensity d) S = markWeight d (unmarkedState S) / (2*d+1)^(n+1) := by
  let κ := 2*d+1
  have hk : κ ≠ 0 := by unfold κ; positivity
  have hρ : occDensity d = (2*d)/κ := rfl
  have hρ' : 1-occDensity d = 1/κ := by rw [hρ]; field_simp; unfold κ; ring
  unfold rdProductWeight markWeight unmarkedState
  rw [Finset.prod_const,Finset.prod_const,hρ',hρ,div_pow,div_pow,one_pow]
  rw [div_mul_div_comm,mul_one,← pow_add]
  have hcard : S.card + ((Finset.univ : Finset (Fin (n+1))) \ S).card = n+1 := by
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
    have hs := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hs
    omega
  rw [hcard]

theorem rd_actual_occupancy_generator_constant (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) :
    actualOccupancyGenerator n d (fun _ => 1) S = 0 := by
  unfold actualOccupancyGenerator occEdge occEnd
  simp

theorem rd_product_weight_stationary_actual_occupancy (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F : Finset (Fin (n+1)) → ℝ) :
    rdExpectation (occDensity d) (actualOccupancyGenerator n d F) = 0 := by
  classical
  let e := unmarkedEquiv (Fin (n+1))
  let v : ValidMarks (Fin (n+1)) 0 → ℝ := fun p => F p.val.1
  have hone (p : ValidMarks (Fin (n+1)) 0) : validMarkedGenerator n 0 d (fun _ => 1) p = 0 := by
    obtain ⟨S,rfl⟩ := unmarkedState_surjective p
    rw [actual_occupancy_is_degree_zero]
    exact rd_actual_occupancy_generator_constant n d S
  have hv (S : Finset (Fin (n+1))) :
      validMarkedGenerator n 0 d v (unmarkedState S) = actualOccupancyGenerator n d F S := by
    rw [actual_occupancy_is_degree_zero]
    rfl
  have hh := actual_valid_marked_generator_weighted_selfadjoint n 0 d (fun _ => 1) v
  simp only [hone,mul_one,mul_zero,zero_mul,Finset.sum_const_zero] at hh
  have hsum := e.sum_comp (fun p => markWeight d p * validMarkedGenerator n 0 d v p)
  rw [hh] at hsum
  change (∑ S : Finset (Fin (n+1)), markWeight d (unmarkedState S) *
    validMarkedGenerator n 0 d v (unmarkedState S)) = 0 at hsum
  simp_rw [hv] at hsum
  change (∑ S : Finset (Fin (n+1)), rdProductWeight (occDensity d) S *
    actualOccupancyGenerator n d F S) = 0
  simp_rw [rd_product_weight_normalized_actual n d hd,div_mul_eq_mul_div]
  rw [← Finset.sum_div,hsum,zero_div]

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_product_weight_normalized_actual
#print axioms RubinsteinDuke.rd_product_weight_stationary_actual_occupancy
