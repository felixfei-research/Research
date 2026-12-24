import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Exact two-direction generating polynomial for finite METASEP

The finite interpolation here is over the actual nonzero distinct phase
nodes. It avoids any formal Schur expansion but yields the same literal
directional polynomial identity. The physical sine weights and seam
representatives are dealt with in the subsequent module.
-/

noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace AsymmetricMETASEP

def phaseFactor (u w : ℂ) : ℂ[X] := 1 - C (w / u) * Polynomial.X

def scaledPhasePolynomial {N : ℕ} (u : Fin N → ℂ) (w : ℂ) : ℂ[X] :=
  ∏ j : Fin N, phaseFactor (u j) w

def phaseProduct {N : ℕ} (u : Fin N → ℂ) (w z : ℂ) : ℂ :=
  ∏ j : Fin N, (1 - (w / u j) * z)

def nodeRatio {N : ℕ} (u : Fin N → ℂ) (δ : ℂ) (i : Fin N) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (δ * u i - u j) / (u i - u j)

def sumTerm {N : ℕ} (u : Fin N → ℂ) (δ : ℂ) (i : Fin N) : ℂ[X] :=
  (C (nodeRatio u δ i / u i) * Polynomial.X) *
    ∏ j ∈ Finset.univ.erase i, phaseFactor (u j) 1

def scalarSumTerm {N : ℕ} (u : Fin N → ℂ) (δ z : ℂ) (i : Fin N) : ℂ :=
  (nodeRatio u δ i / u i) * z * ∏ j ∈ Finset.univ.erase i, (1 - (1 / u j) * z)

private theorem eval_scaled_phase {N : ℕ} (u : Fin N → ℂ) (w z : ℂ) :
    (scaledPhasePolynomial u w).eval z = phaseProduct u w z := by
  simp only [scaledPhasePolynomial, phaseProduct, Polynomial.eval_prod, phaseFactor,
    eval_sub, eval_one, eval_mul, eval_C, eval_X]

private theorem eval_sum_term {N : ℕ} (u : Fin N → ℂ) (δ z : ℂ) (i : Fin N) :
    (sumTerm u δ i).eval z = scalarSumTerm u δ z i := by
  simp only [sumTerm, scalarSumTerm, Polynomial.eval_prod, phaseFactor,
    eval_sub, eval_one, eval_mul, eval_C, eval_X]

private theorem phase_factor_degree (u w : ℂ) : (phaseFactor u w).natDegree ≤ 1 := by
  have h : (C (w / u) * Polynomial.X : ℂ[X]).natDegree ≤ 0 + 1 :=
    natDegree_mul_le_of_le (by simp) (by simp)
  unfold phaseFactor
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using h))

private theorem phase_product_degree {ι : Type*} (s : Finset ι) (u : ι → ℂ) (w : ℂ) :
    (∏ i ∈ s, phaseFactor (u i) w).natDegree ≤ s.card := by
  calc
    _ ≤ ∑ i ∈ s, (phaseFactor (u i) w).natDegree := Polynomial.natDegree_prod_le s (fun i => phaseFactor (u i) w)
    _ ≤ ∑ _i ∈ s, (1 : ℕ) := Finset.sum_le_sum (fun i _ => phase_factor_degree (u i) w)
    _ = s.card := by simp

private theorem scaled_phase_degree {N : ℕ} (u : Fin N → ℂ) (w : ℂ) :
    (scaledPhasePolynomial u w).natDegree ≤ N := by
  simpa only [scaledPhasePolynomial, Finset.card_univ, Fintype.card_fin] using
    phase_product_degree (Finset.univ : Finset (Fin N)) u w

private theorem sum_term_degree {N : ℕ} (u : Fin N → ℂ) (δ : ℂ) (i : Fin N) :
    (sumTerm u δ i).natDegree ≤ N := by
  have hi : ((Finset.univ : Finset (Fin N)).erase i).card + 1 = N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_erase_add_one (Finset.mem_univ i))
  have hu : (C (nodeRatio u δ i / u i) * Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [zero_add] using
      (natDegree_mul_le_of_le (p := C (nodeRatio u δ i / u i)) (q := (Polynomial.X : ℂ[X]))
        (m := 0) (n := 1) (by simp) (by simp))
  exact (natDegree_mul_le_of_le hu (phase_product_degree (Finset.univ.erase i) u 1)).trans
    (by omega)

private theorem phase_product_at_node {N : ℕ} (u : Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (i : Fin N) (δ : ℂ) :
    phaseProduct u δ (u i) = (1 - δ) *
      ∏ j ∈ Finset.univ.erase i, (1 - (δ / u j) * u i) := by
  have he : (δ / u i) * u i = δ := div_mul_cancel₀ δ (hu i)
  unfold phaseProduct
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => 1 - (δ / u j) * u i)
    (Finset.mem_univ i), he]

private theorem scalar_sum_term_at_off_node {N : ℕ} (u : Fin N → ℂ)
    (hu : ∀ j, u j ≠ 0) (δ : ℂ) (i j : Fin N) (hij : i ≠ j) :
    scalarSumTerm u δ (u i) j = 0 := by
  unfold scalarSumTerm
  have hi : i ∈ (Finset.univ : Finset (Fin N)).erase j :=
    Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  have hz : 1 - (1 / u i) * u i = 0 := by rw [div_mul_cancel₀ 1 (hu i), sub_self]
  rw [Finset.prod_eq_zero hi hz, mul_zero]

private theorem node_ratio_product_cancel {N : ℕ} (u : Fin N → ℂ)
    (hu : ∀ j, u j ≠ 0) (hInj : Function.Injective u) (δ : ℂ) (i : Fin N) :
    nodeRatio u δ i * (∏ j ∈ Finset.univ.erase i, (1 - (1 / u j) * u i)) =
      ∏ j ∈ Finset.univ.erase i, (1 - (δ / u j) * u i) := by
  unfold nodeRatio
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hij : u i - u j ≠ 0 :=
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 ((hInj h).symm))
  field_simp [hu j, hij] <;> ring

private theorem scalar_sum_at_node {N : ℕ} (u : Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (hInj : Function.Injective u) (δ : ℂ) (i : Fin N) :
    (∑ j : Fin N, scalarSumTerm u δ (u i) j) =
      ∏ j ∈ Finset.univ.erase i, (1 - (δ / u j) * u i) := by
  rw [Finset.sum_eq_single i]
  · unfold scalarSumTerm
    rw [div_mul_cancel₀ _ (hu i)]
    exact node_ratio_product_cancel u hu hInj δ i
  · intro j _ hj
    exact scalar_sum_term_at_off_node u hu δ i j hj.symm
  · exact fun hn => False.elim (hn (Finset.mem_univ _))

/-- Degree at most N and the N+1 distinct roots (0 and the actual phase sites)
prove the original determinant coefficient sum, including δ=1. -/
theorem exact_node_ratio_polynomial {N : ℕ} (u : Fin N → ℂ)
    (hu : ∀ j, u j ≠ 0) (hInj : Function.Injective u) (δ : ℂ) :
    C (δ - 1) * (∑ i : Fin N, sumTerm u δ i) =
      scaledPhasePolynomial u 1 - scaledPhasePolynomial u δ := by
  classical
  let l : ℂ[X] := C (δ - 1) * (∑ i : Fin N, sumTerm u δ i)
  let r : ℂ[X] := scaledPhasePolynomial u 1 - scaledPhasePolynomial u δ
  let S : Finset ℂ := insert (0 : ℂ) (Finset.univ.image u)
  have hn0 : (0 : ℂ) ∉ Finset.univ.image u := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hu i hi
  have hSc : S.card = N + 1 := by
    unfold S
    rw [Finset.card_insert_of_notMem hn0, Finset.card_image_of_injective _ hInj]
    simp
  have hdL : l.natDegree ≤ N := by
    have hf : (∑ i : Fin N, sumTerm u δ i).natDegree ≤ N :=
      natDegree_sum_le_of_forall_le Finset.univ _ (fun i _ => sum_term_degree u δ i)
    unfold l
    exact (natDegree_mul_le_of_le (by simp only [natDegree_C, le_refl] : (C (δ - 1)).natDegree ≤ 0) hf).trans (by simp)
  have hdR : r.natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le (scaled_phase_degree u 1) (scaled_phase_degree u δ))
  have hEval (z : ℂ) (hz : z ∈ S) : l.eval z = r.eval z := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [l, r, Polynomial.eval_finset_sum, eval_sum_term, scalarSumTerm, eval_scaled_phase, phaseProduct]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [l, r, eval_mul, eval_C, Polynomial.eval_finset_sum, eval_sum_term,
        eval_sub, eval_scaled_phase]
      rw [scalar_sum_at_node u hu hInj δ i, phase_product_at_node u hu i 1,
        phase_product_at_node u hu i δ]
      ring
  change l = r
  by_contra hne
  have hp : l - r ≠ 0 := sub_ne_zero.mpr hne
  have hR : S.val ⊆ (l - r).roots := by
    intro z hz
    exact (mem_roots hp).mpr (by
      change (l - r).eval z = 0
      rw [eval_sub, hEval z hz, sub_self])
  have hsmall := Polynomial.card_le_degree_of_subset_roots hR
  have hD := (natDegree_sub_le l r).trans (max_le hdL hdR)
  omega

theorem exact_node_ratio_scalar {N : ℕ} (u : Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (hInj : Function.Injective u) (δ z : ℂ) :
    (δ - 1) * (∑ i : Fin N, scalarSumTerm u δ z i) =
      phaseProduct u 1 z - phaseProduct u δ z := by
  have hh := congrArg (fun p : ℂ[X] => p.eval z) (exact_node_ratio_polynomial u hu hInj δ)
  simpa only [eval_mul, eval_C, eval_sub, Polynomial.eval_finset_sum, eval_sum_term,
    eval_scaled_phase] using hh

private theorem phase_move_difference {N : ℕ} (u : Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (δ z : ℂ) (hδ : δ ≠ 0) (i : Fin N) :
    phaseProduct (Function.update u i (δ * u i)) 1 z - phaseProduct u 1 z =
      ((1 - δ⁻¹) * ((1 / u i) * z)) *
        (∏ j ∈ Finset.univ.erase i, (1 - (1 / u j) * z)) := by
  classical
  have he : (∏ j ∈ Finset.univ.erase i, (1 - (1 / Function.update u i (δ * u i) j) * z)) =
      ∏ j ∈ Finset.univ.erase i, (1 - (1 / u j) * z) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hs : (1 - (1 / (δ * u i)) * z) - (1 - (1 / u i) * z) =
      (1 - δ⁻¹) * ((1 / u i) * z) := by field_simp [hδ, hu i] <;> ring
  unfold phaseProduct
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin N => 1 - (1 / Function.update u i (δ * u i) j) * z) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin N => 1 - (1 / u j) * z) (Finset.mem_univ i),
    Function.update_self, he, ← sub_mul, hs]

/-- Literal rank-one coordinate update of the product, with no assumption that
the moved phases remain distinct. A zero physical collision weight is supplied
by the next geometric module, not by omitting the phase from this sum. -/
theorem exact_weighted_phase_update {N : ℕ} (u : Fin N → ℂ) (hu : ∀ j, u j ≠ 0)
    (hInj : Function.Injective u) (δ z c γ : ℂ) (hδ : δ ≠ 0) :
    (∑ i : Fin N, γ * (c * nodeRatio u δ i) *
      (phaseProduct (Function.update u i (δ * u i)) 1 z - phaseProduct u 1 z)) =
      γ * (c / δ) * (phaseProduct u 1 z - phaseProduct u δ z) := by
  calc
    _ = ∑ i : Fin N, (γ * (c / δ) * (δ - 1)) * scalarSumTerm u δ z i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [phase_move_difference u hu δ z hδ i]
      unfold scalarSumTerm
      field_simp [hδ, hu i] <;> ring
    _ = (γ * (c / δ)) * ((δ - 1) * ∑ i : Fin N, scalarSumTerm u δ z i) := by
      rw [← Finset.mul_sum, mul_assoc]
    _ = _ := by rw [exact_node_ratio_scalar u hu hInj δ z]

end AsymmetricMETASEP
