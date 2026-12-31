import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Literal bounded rank-one operators and countable positive Gram sums.
These are the actual complex Hilbert-space operators associated with the
configuration-space purification; no finite-dimensional surrogate. -/
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rankDensity (u : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight u

theorem rankDensity_apply (u v : H) : rankDensity u v = ⟪u, v⟫_ℂ • u := rfl

theorem rankDensity_norm (u : H) : ‖rankDensity u‖ = ‖u‖ ^ 2 := by
  rw [rankDensity, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, pow_two]

theorem rankDensity_pair (u v : H) :
    ⟪v, rankDensity u v⟫_ℂ = ((‖⟪u,v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankDensity_apply, inner_smul_right, ← inner_conj_symm v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {ι : Type*}

theorem rankDensity_summable (a : ι → H)
    (ha : Summable (fun i => ‖a i‖ ^ 2)) : Summable (fun i => rankDensity (a i)) := by
  apply Summable.of_norm
  simpa only [rankDensity_norm] using ha

def ensembleOperator (a : ι → H) : H →L[ℂ] H :=
  ∑' i, rankDensity (a i)

theorem ensembleOperator_apply_sum (a : ι → H) (ha : Summable (fun i => ‖a i‖ ^ 2)) (v : H) :
    HasSum (fun i => ⟪a i,v⟫_ℂ • a i) (ensembleOperator a v) := by
  simpa only [ensembleOperator, rankDensity_apply] using
    ((rankDensity_summable a ha).hasSum.mapL (ContinuousLinearMap.apply ℂ H v))

theorem ensembleOperator_pair_sum (a : ι → H) (ha : Summable (fun i => ‖a i‖ ^ 2)) (v : H) :
    HasSum (fun i => ((‖⟪a i,v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪v, ensembleOperator a v⟫_ℂ := by
  convert (ensembleOperator_apply_sum a ha v).mapL (innerSL ℂ v) using 1
  ext i
  simpa only [innerSL_apply, rankDensity_apply] using (rankDensity_pair (a i) v).symm

#print axioms rankDensity_norm
#print axioms rankDensity_pair
#print axioms rankDensity_summable
#print axioms ensembleOperator_apply_sum
#print axioms ensembleOperator_pair_sum
end GarrigueFull
