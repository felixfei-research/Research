import GarriguePhysicalColumnGrid
import GarrigueEnsembleBasisTail

set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal InnerProductSpace
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ:Type*} [DecidableEq κ]

theorem ensemble_basisTail_summable (a:lp (fun _:ι=>H) 2) (b:HilbertBasis κ ℂ H) (s:Finset κ) :
    Summable (fun i=>‖basisTail b s (a i)‖^2) :=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>pow_le_pow_left₀ (norm_nonneg _) (basisTail_norm_le b s (a i)) 2)
    (hilbertColumn_summable a)

theorem ensemble_basisTail_finiteProjection (a:lp (fun _:ι=>H) 2) (b:HilbertBasis κ ℂ H)
    (S:Submodule ℂ H) [FiniteDimensional ℂ S] (ε:ℝ) (hε:0<ε) :
    ∃ s:Finset κ,(∑' i,‖basisTail b s (a i)‖^2)≤
      2*(∑' i,‖a i-S.starProjection (a i)‖^2)+2*ε^2*‖a‖^2 := by
  obtain ⟨s,hs⟩:=basisTail_bound_by_finiteProjection b S hε
  have h1:Summable (fun i=>‖a i-S.starProjection (a i)‖^2) :=
    ensembleMap_summable (ContinuousLinearMap.id ℂ H-S.starProjection) _ (hilbertColumn_summable a)
  have h2:=hilbertColumn_summable a
  refine ⟨s,?_⟩
  rw [hilbertColumn_norm_sq,←h1.tsum_mul_left,←h2.tsum_mul_left,←(h1.mul_left 2).tsum_add (h2.mul_left (2*ε^2))]
  exact (ensemble_basisTail_summable a b s).tsum_le_tsum (fun i=>hs (a i))
    ((h1.mul_left 2).add (h2.mul_left (2*ε^2)))

theorem canonicalFactor_tail_columns_real (a:lp (fun _:ι=>H) 2)
    (b:HilbertBasis κ ℂ H) (A:H→L[ℂ] H) (hA:A.adjoint=A)
    (hEq:A.comp A=ensembleOperator a) (hsA:Summable (fun j=>‖A (b j)‖^2)) (s:Finset κ) :
    (∑' j,if j∈s then 0 else ‖A (b j)‖^2)=∑' i,‖basisTail b s (a i)‖^2 := by
  have h := canonicalFactor_tail_ensemble a (hilbertColumn_summable a) b A hA hEq s
  have hs:Summable (fun j=>if j∈s then 0 else ‖A (b j)‖^2) :=
    Summable.of_nonneg_of_le (fun _=>by split <;> positivity) (fun _=>by split <;> first | exact le_rfl | positivity) hsA
  have h1 : (∑' j,if j∈s then 0 else ENNReal.ofReal (‖A (b j)‖^2))=
      ENNReal.ofReal (∑' j,if j∈s then 0 else ‖A (b j)‖^2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>by split <;> positivity) hs]
    congr 1;funext j;split <;> simp_all
  have h2 : (∑' i,∑' j,if j∈s then 0 else ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖^2))=
      ENNReal.ofReal (∑' i,‖basisTail b s (a i)‖^2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (ensemble_basisTail_summable a b s)]
    congr 1;funext i
    rw [basisTail_norm_square,ENNReal.ofReal_tsum_of_nonneg (fun _=>by split <;> positivity)
      (Summable.of_nonneg_of_le (fun _=>by split <;> positivity) (fun _=>by split <;> first | exact le_rfl | positivity)
        (basis_squared_coeff_sum b (a i)).summable)]
    congr 1;funext j;split <;> simp_all
  rw [h1,h2] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _=>by split <;> positivity)
    (tsum_nonneg fun _=>sq_nonneg _)).mp h

#print axioms ensemble_basisTail_finiteProjection
#print axioms canonicalFactor_tail_columns_real
end GarrigueFull
