import GarrigueEnsembleBoundedProbe

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ:Type*} [DecidableEq κ]

theorem ensemble_basis_tail (a:ι→H) (ha:Summable (fun i=>‖a i‖^2))
    (b:HilbertBasis κ ℂ H) (s:Finset κ) :
    (∑' j,if j∈s then 0 else ENNReal.ofReal (Complex.re ⟪b j,ensembleOperator a (b j)⟫_ℂ))=
      ∑' i,∑' j,if j∈s then 0 else ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖^2) := by
  calc
    _ = ∑' j,∑' i,if j∈s then 0 else ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖^2) := by
      congr 1;funext j
      by_cases hj:j∈s
      · simp [hj]
      · simp only [hj,if_false]
        rw [←(ensembleOperator_pair_real a ha (b j)).tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (ensembleOperator_pair_real a ha (b j)).summable]
    _ = _ := ENNReal.tsum_comm

theorem canonicalFactor_tail_ensemble (a:ι→H) (ha:Summable (fun i=>‖a i‖^2))
    (b:HilbertBasis κ ℂ H) (A:H→L[ℂ] H) (hA:A.adjoint=A)
    (hEq:A.comp A=ensembleOperator a) (s:Finset κ) :
    (∑' j,if j∈s then 0 else ENNReal.ofReal (‖A (b j)‖^2))=
      ∑' i,∑' j,if j∈s then 0 else ENNReal.ofReal (‖⟪a i,b j⟫_ℂ‖^2) := by
  rw [←ensemble_basis_tail a ha b s]
  congr 1;funext j
  by_cases hj:j∈s
  · simp [hj]
  · simp only [hj,if_false,←hEq]
    congr 1
    change ‖A (b j)‖^2=Complex.re ⟪b j,A (A (b j))⟫_ℂ
    have he := ContinuousLinearMap.adjoint_inner_right A (b j) (A (b j))
    rw [hA] at he
    rw [he,inner_self_eq_norm_sq_to_K]; simp [pow_two,Complex.mul_re]

#print axioms ensemble_basis_tail
#print axioms canonicalFactor_tail_ensemble
end GarrigueFull
