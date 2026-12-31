import GarrigueDensityOperatorFactor
import Mathlib.Analysis.InnerProductSpace.StarOrder

noncomputable section
open scoped InnerProductSpace ENNReal ComplexOrder
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*}

theorem ensembleOperator_positive (a : ι → H) (ha : Summable (fun i => ‖a i‖ ^ 2)) :
    (ensembleOperator a).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro v
  have hp := ensembleOperator_pair_sum a ha v
  have hr := ensembleOperator_pair_real a ha v
  have h : ⟪v,ensembleOperator a v⟫_ℂ = ((Complex.re ⟪v,ensembleOperator a v⟫_ℂ : ℝ) : ℂ) :=
    HasSum.unique hp (by simpa only [Complex.ofRealCLM_apply] using hr.mapL Complex.ofRealCLM)
  rw [← inner_conj_symm (ensembleOperator a v) v, h]
  simpa using ensembleOperator_diag_nonnegative a ha v

theorem positiveOperator_selfAdjoint_factor (Γ : H →L[ℂ] H) (hΓ : Γ.IsPositive) :
    ∃ A : H →L[ℂ] H, A.adjoint = A ∧ A.comp A = Γ := by
  obtain ⟨A,hA,_,hAA⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hΓ.isSelfAdjoint hΓ.spectrumRestricts
  refine ⟨A,?_,hAA⟩
  simpa only [ContinuousLinearMap.star_eq_adjoint] using hA.star_eq

theorem positiveTrace_one_ensemble (b : HilbertBasis ι ℂ H)
    (Γ : H →L[ℂ] H) (hΓ : Γ.IsPositive) (hTr : positiveTrace b Γ = 1) :
    ∃ A : H →L[ℂ] H, A.adjoint = A ∧ A.comp A = Γ ∧
      Summable (fun i => ‖A (b i)‖ ^ 2) ∧ (∑' i, ‖A (b i)‖ ^ 2) = 1 ∧
      ensembleOperator (fun i => A (b i)) = Γ := by
  obtain ⟨A,hA,hAA⟩ := positiveOperator_selfAdjoint_factor Γ hΓ
  have hf : positiveTrace b (A.comp A) ≠ ⊤ := by rw [hAA,hTr]; exact ENNReal.one_ne_top
  have hs := finiteTrace_factor_summable b A hA hf
  have he := ensembleOperator_of_selfAdjoint_factor b A hA hf
  refine ⟨A,hA,hAA,hs,?_,he.trans hAA⟩
  have ht := ensembleOperator_trace b (fun i => A (b i)) hs
  rw [he,hAA,hTr] at ht
  have ht' := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at ht'
  exact ht'.symm

theorem positiveTrace_one_independent_basis (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis κ ℂ H) (Γ : H →L[ℂ] H) (hΓ : Γ.IsPositive)
    (hTr : positiveTrace b Γ = 1) : positiveTrace c Γ = 1 := by
  obtain ⟨A,_,_,hs,hm,he⟩ := positiveTrace_one_ensemble b Γ hΓ hTr
  rw [← he,ensembleOperator_trace c _ hs,hm]
  simp

#print axioms ensembleOperator_positive
#print axioms positiveOperator_selfAdjoint_factor
#print axioms positiveTrace_one_ensemble
#print axioms positiveTrace_one_independent_basis
end GarrigueFull
