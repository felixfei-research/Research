import NeutralFrohlichActualDisjointGram

/-! The exact N-uniform short-field estimate, including the commutator's
vacuum trace term. The Fock CCR norm relation and real commutator pairing
are explicit input identities; the estimates use the literal vector-valued
smearings and actual disjoint supports. No Fock construction is asserted. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichGram

section Residual
variable {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]

theorem disjoint_supported_real_sum_sq (s : ι → Set Y)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (r : ι → Y → ℝ) (hr : ∀ i y, y ∉ s i → r i y = 0) (y : Y) :
    (∑ i, r i y)^2 = ∑ i, (r i y)^2 := by
  classical
  by_cases he : ∃ i, y ∈ s i
  · obtain ⟨i, hi⟩ := he
    have hz : ∀ j, j ≠ i → r j y = 0 := by
      intro j hji
      exact hr j y (fun hj => Set.disjoint_left.mp (hd hji) hj hi)
    have hsum : ∑ j, r j y = r i y := Finset.sum_eq_single i
      (fun j _ hj => hz j hj) (fun hh => False.elim (hh (Finset.mem_univ _)))
    have hsumsq : ∑ j, (r j y)^2 = (r i y)^2 := Finset.sum_eq_single i
      (fun j _ hj => by rw [hz j hj]; norm_num) (fun hh => False.elim (hh (Finset.mem_univ _)))
    rw [hsum, hsumsq]
  · push_neg at he
    simp_rw [show ∀ i, r i y = 0 from fun i => hr i y (he i)]
    simp

theorem disjoint_supported_real_sum_integral_sq (μ : Measure Y) (s : ι → Set Y)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (r : ι → Y → ℝ)
    (hr : ∀ i y, y ∉ s i → r i y = 0) (hLp : ∀ i, MemLp (r i) 2 μ) :
    (∫ y, ‖∑ i, r i y‖^2 ∂μ) = ∑ i, ∫ y, ‖r i y‖^2 ∂μ := by
  classical
  simp_rw [Real.norm_eq_abs, sq_abs, disjoint_supported_real_sum_sq s hd r hr]
  rw [integral_finset_sum]
  intro i _
  exact (memLp_two_iff_integrable_sq (hLp i).1).mp (hLp i)

/-- Scalar overlap absolutely vanishes even when the derivative of another
moving centre's radius is nonzero. -/
theorem disjoint_supported_cross_integral_zero (μ : Measure Y) {s t : Set Y}
    (hd : Disjoint s t) (f g : Y → ℝ)
    (hf : ∀ y ∉ s, f y = 0) (hg : ∀ y ∉ t, g y = 0) :
    (∫ y, f y * g y ∂μ) = 0 := by
  have he : (fun y => f y * g y) = 0 := by
    funext y
    by_cases h : y ∈ s
    · rw [hg y (fun ht => Set.disjoint_left.mp hd h ht), mul_zero]
      rfl
    · rw [hf y h, zero_mul]
      rfl
  rw [he]
  change (∫ _y : Y, (0 : ℝ) ∂μ) = 0
  simp

end Residual

section Field
variable {Y E ι : Type*} [MeasurableSpace Y] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

def actualSmear (μ : Measure Y) (h : Y → ℝ) (g : Y → E) : E := ∫ y, h y • g y ∂μ

theorem field_sum_sq_le (f g : E) : ‖f+g‖^2 ≤ 2*‖f‖^2+2*‖g‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (f+g)) (norm_add_le f g) 2
  nlinarith [sq_nonneg (‖f‖-‖g‖)]

/-- For a fixed electronic configuration, the shifted annihilation
components are exactly the smearing of g. The creator's norm difference
is the CCR vacuum term. The bound keeps G with an N-free coefficient
and has a separate vacuum trace of order N. -/
theorem actual_field_gram_CCR_bound (μ : Measure Y) (s : ι → Set Y)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (h : ι → Fin 3 → Y → ℝ) (g : Y → E) (bd : ι → Fin 3 → E) (ψ : E)
    (hzero : ∀ i l y, y ∉ s i → h i l y = 0)
    (hh : ∀ i l, MemLp (h i l) 2 μ) (hg : MemLp g 2 μ)
    (C : ℝ) (hC : 0 ≤ C)
    (htrace : ∀ i, ∑ l, (∫ y, ‖h i l y‖ ^ 2 ∂μ) ≤ C)
    (hCCR : ∀ i l, ‖bd i l‖^2 = ‖actualSmear μ (h i l) g‖^2 +
      (∫ y, ‖h i l y‖^2 ∂μ)*‖ψ‖^2) :
    (∑ i, ∑ l, ‖actualSmear μ (h i l) g + bd i l‖^2) ≤
      4*C*(∫ y, ‖g y‖^2 ∂μ)+2*C*(Fintype.card ι:ℝ)*‖ψ‖^2 := by
  classical
  have hAn := actual_disjoint_block_gram_bound μ s hs hd h g hzero hh hg C hC htrace
  change (∑ i, ∑ l, ‖actualSmear μ (h i l) g‖^2) ≤ C*(∫ y, ‖g y‖^2 ∂μ) at hAn
  have hV : (∑ i, ∑ l, (∫ y, ‖h i l y‖^2 ∂μ)) ≤ C*(Fintype.card ι:ℝ) := by
    calc
      _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => htrace i
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ i, ∑ l, (2*‖actualSmear μ (h i l) g‖^2+2*‖bd i l‖^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => field_sum_sq_le _ _
    _ = 4*(∑ i, ∑ l, ‖actualSmear μ (h i l) g‖^2) +
        2*(∑ i, ∑ l, (∫ y, ‖h i l y‖^2 ∂μ))*‖ψ‖^2 := by
      simp_rw [hCCR]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hAn (show (0:ℝ) ≤ 4 by norm_num)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV (show (0:ℝ) ≤ 2 by norm_num)) (sq_nonneg ‖ψ‖)
      linarith

/-- Pointwise residual contraction after disjoint support identity. -/
theorem actual_residual_smear_sq_bound (μ : Measure Y) (s : ι → Set Y)
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (r : ι → Y → ℝ)
    (hr : ∀ i y, y ∉ s i → r i y = 0) (hLp : ∀ i, MemLp (r i) 2 μ)
    (g : Y → E) (hg : MemLp g 2 μ) :
    ‖actualSmear μ (fun y => ∑ i, r i y) g‖^2 ≤
      (∑ i, ∫ y, ‖r i y‖^2 ∂μ)*(∫ y, ‖g y‖^2 ∂μ) := by
  have hh : MemLp (fun y => ∑ i, r i y) 2 μ := memLp_finset_sum _ fun i _ => hLp i
  unfold actualSmear
  have h := real_smul_integral_sq_le μ _ g hh hg
  rw [disjoint_supported_real_sum_integral_sq μ s hd r hr hLp] at h
  exact h

end Field
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.disjoint_supported_real_sum_sq
#print axioms NeutralFrohlichGram.disjoint_supported_real_sum_integral_sq
#print axioms NeutralFrohlichGram.disjoint_supported_cross_integral_zero
#print axioms NeutralFrohlichGram.field_sum_sq_le
#print axioms NeutralFrohlichGram.actual_field_gram_CCR_bound
#print axioms NeutralFrohlichGram.actual_residual_smear_sq_bound

