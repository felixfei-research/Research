import GarrigueDensityOperatorRank

noncomputable section
open scoped InnerProductSpace ENNReal
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

theorem ensembleOperator_pair_real (a : ι → H)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (v : H) :
    HasSum (fun i => ‖⟪a i,v⟫_ℂ‖ ^ 2) (Complex.re ⟪v, ensembleOperator a v⟫_ℂ) := by
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
    ((ensembleOperator_pair_sum a ha v).mapL Complex.reCLM)

theorem ensembleOperator_diag_nonnegative (a : ι → H)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) (v : H) :
    0 ≤ Complex.re ⟪v, ensembleOperator a v⟫_ℂ := by
  rw [← (ensembleOperator_pair_real a ha v).tsum_eq]
  exact tsum_nonneg (fun _ => sq_nonneg _)

theorem basis_squared_coeff_sum (b : HilbertBasis κ ℂ H) (u : H) :
    HasSum (fun j => ‖⟪u,b j⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
  convert (b.hasSum_inner_mul_inner u u).mapL Complex.reCLM using 1
  · ext j
    rw [Complex.reCLM_apply, ← inner_conj_symm (b j) u, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    simp [pow_two, Complex.mul_re]

def positiveTrace (b : HilbertBasis κ ℂ H) (Γ : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (Complex.re ⟪b j, Γ (b j)⟫_ℂ)

theorem ensembleOperator_trace (b : HilbertBasis κ ℂ H) (a : ι → H)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) :
    positiveTrace b (ensembleOperator a) = ENNReal.ofReal (∑' i, ‖a i‖ ^ 2) := by
  unfold positiveTrace
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖ ^ 2) := by
      congr 1; funext j
      rw [← (ensembleOperator_pair_real a ha (b j)).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (ensembleOperator_pair_real a ha (b j)).summable]
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖ ^ 2) := ENNReal.tsum_comm
    _ = ∑' i, ENNReal.ofReal (‖a i‖ ^ 2) := by
      congr 1; funext i
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) (basis_squared_coeff_sum b (a i)).summable,
        (basis_squared_coeff_sum b (a i)).tsum_eq]
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) ha).symm

#print axioms ensembleOperator_pair_real
#print axioms ensembleOperator_diag_nonnegative
#print axioms basis_squared_coeff_sum
#print axioms ensembleOperator_trace
end GarrigueFull
