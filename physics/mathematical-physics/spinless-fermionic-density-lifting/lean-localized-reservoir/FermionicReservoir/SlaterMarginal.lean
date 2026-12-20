import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import FermionicReservoir.PiProductBridge
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Exact Slater marginal for the localized pure reservoir

Authoring draft on the pinned interface; not compiled or accepted as coverage.
The separate CDF construction must prove the orbital Gram hypotheses for the
actual cell orbitals. No theorem here assumes its claimed first marginal.
-/

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace FermionicReservoir

variable {E : Type*} [MeasurableSpace E]
variable {μ : Measure E} [SigmaFinite μ]

/-- Orbitals in the rows, particle positions in the columns. -/
def orbitalMatrix {N : ℕ} (u : Fin N → E → ℂ) (x : Fin N → E) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun j i => u j (x i)

noncomputable def slaterDet {N : ℕ} (u : Fin N → E → ℂ) (x : Fin N → E) : ℂ :=
  (orbitalMatrix u x).det

noncomputable def normalizedSlater {N : ℕ} (u : Fin N → E → ℂ)
    (x : Fin N → E) : ℂ :=
  (Real.sqrt (Nat.factorial N : ℝ) : ℂ)⁻¹ * slaterDet u x

private def parity {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

private lemma conj_parity_mul_self {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    conj (parity σ) * parity σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [parity, hs]

theorem slaterDet_permute {N : ℕ} (u : Fin N → E → ℂ) (x : Fin N → E)
    (σ : Equiv.Perm (Fin N)) :
    slaterDet u (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * slaterDet u x := by
  exact Matrix.det_permute' σ (orbitalMatrix u x)

theorem normalizedSlater_permute {N : ℕ} (u : Fin N → E → ℂ) (x : Fin N → E)
    (σ : Equiv.Perm (Fin N)) :
    normalizedSlater u (x ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * normalizedSlater u x := by
  simp only [normalizedSlater, slaterDet_permute]
  ring

private theorem perm_eq_of_tail_eq {n : ℕ} {σ τ : Equiv.Perm (Fin (n+1))}
    (h : ∀ i : Fin n, σ i.succ = τ i.succ) : σ = τ := by
  have h0 : σ 0 = τ 0 := by
    obtain ⟨j, hj⟩ := τ.surjective (σ 0)
    revert hj
    refine Fin.cases ?_ (fun i hi => ?_) j
    · intro hz
      exact hz.symm
    · have he : σ i.succ = σ 0 := (h i).trans hi
      exact (Fin.succ_ne_zero i (σ.injective he)).elim
  exact Equiv.ext (fun i => Fin.cases h0 h i)

private theorem sum_perm_first {n : ℕ} (f : Fin (n+1) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n+1)), f (σ 0)) =
      (Nat.factorial n : ℂ) * ∑ j, f j := by
  rw [Finset.univ_perm_fin_succ, Finset.sum_map]
  change (∑ p : Fin (n+1) × Equiv.Perm (Fin n),
      f (Equiv.Perm.decomposeFin.symm p 0)) = _
  rw [Fintype.sum_prod_type]
  simp [Equiv.Perm.decomposeFin_symm_apply_zero, Fintype.card_perm, nsmul_eq_mul,
    Finset.mul_sum]

private def orbitalPair {N : ℕ} (u : Fin N → E → ℂ) (i j : Fin N) (x : E) : ℂ :=
  conj (u i x) * u j x

/-- A single pair of permutations in the product of determinant expansions. -/
private noncomputable def tailTerm {n : ℕ} (u : Fin (n+1) → E → ℂ) (x : E)
    (σ τ : Equiv.Perm (Fin (n+1))) (y : Fin n → E) : ℂ :=
  (conj (parity σ) * parity τ * orbitalPair u (σ 0) (τ 0) x) *
    ∏ i : Fin n, orbitalPair u (σ i.succ) (τ i.succ) (y i)

private theorem det_pair_expansion {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (x : E) (y : Fin n → E) :
    conj (slaterDet u (Fin.cons x y)) * slaterDet u (Fin.cons x y) =
      ∑ σ : Equiv.Perm (Fin (n+1)), ∑ τ : Equiv.Perm (Fin (n+1)),
        tailTerm u x σ τ y := by
  simp only [slaterDet, Matrix.det_apply', map_sum]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  simp only [tailTerm, orbitalPair, parity, orbitalMatrix, map_mul, map_prod,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib]
  ring

private theorem integrable_tailTerm {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (hI : ∀ i j, Integrable (orbitalPair u i j) μ)
    (x : E) (σ τ : Equiv.Perm (Fin (n+1))) :
    Integrable (tailTerm u x σ τ) (Measure.pi (fun _ : Fin n => μ)) := by
  unfold tailTerm
  exact (Integrable.fintype_prod (fun i : Fin n => hI (σ i.succ) (τ i.succ))).const_mul _

private theorem tailTerm_integral_diag {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (hGram : ∀ i j, (∫ x, orbitalPair u i j x ∂μ) = if i = j then 1 else 0)
    (x : E) (σ τ : Equiv.Perm (Fin (n+1))) :
    (∫ y, tailTerm u x σ τ y ∂(Measure.pi (fun _ : Fin n => μ))) =
      if σ = τ then orbitalPair u (σ 0) (σ 0) x else 0 := by
  unfold tailTerm
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  simp_rw [hGram]
  by_cases he : σ = τ
  · subst τ
    simp [conj_parity_mul_self]
  · rw [if_neg he]
    have hi : ∃ i : Fin n, σ i.succ ≠ τ i.succ := by
      by_contra! hh
      exact he (perm_eq_of_tail_eq hh)
    obtain ⟨i, hi⟩ := hi
    have hp : (∏ k : Fin n, (if σ k.succ = τ k.succ then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp, mul_zero]

/-- The exact unnormalized first marginal. The factorial counts tail permutations. -/
theorem integral_slaterDet_conj_mul {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (hI : ∀ i j, Integrable (fun x => conj (u i x) * u j x) μ)
    (hGram : ∀ i j, (∫ x, conj (u i x) * u j x ∂μ) = if i = j then 1 else 0)
    (x : E) :
    (∫ y : Fin n → E,
        conj (slaterDet u (Fin.cons x y)) * slaterDet u (Fin.cons x y)
          ∂(Measure.pi (fun _ : Fin n => μ))) =
      (Nat.factorial n : ℂ) * ∑ j, conj (u j x) * u j x := by
  have hTail (σ τ : Equiv.Perm (Fin (n+1))) :=
    integrable_tailTerm (μ := μ) u hI x σ τ
  have hSum (σ : Equiv.Perm (Fin (n+1))) :
      Integrable (fun y : Fin n → E => ∑ τ, tailTerm u x σ τ y)
        (Measure.pi (fun _ : Fin n => μ)) :=
    integrable_finset_sum _ (fun τ _ => hTail σ τ)
  simp_rw [det_pair_expansion]
  rw [integral_finset_sum _ (fun σ _ => hSum σ)]
  calc
    _ = ∑ σ : Equiv.Perm (Fin (n+1)), ∑ τ : Equiv.Perm (Fin (n+1)),
          ∫ y, tailTerm u x σ τ y ∂(Measure.pi (fun _ : Fin n => μ)) := by
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          exact integral_finset_sum _ (fun τ _ => hTail σ τ)
    _ = (Nat.factorial n : ℂ) * ∑ j, conj (u j x) * u j x := by
          simp_rw [tailTerm_integral_diag u hGram x]
          calc
            (∑ σ : Equiv.Perm (Fin (n+1)), ∑ τ : Equiv.Perm (Fin (n+1)),
                if σ = τ then orbitalPair u (σ 0) (σ 0) x else 0) =
                ∑ σ : Equiv.Perm (Fin (n+1)), orbitalPair u (σ 0) (σ 0) x := by
                  refine Finset.sum_congr rfl (fun σ _ => ?_)
                  rw [Finset.sum_eq_single σ]
                  · simp
                  · intro τ _ hne
                    simp [Ne.symm hne]
                  · simp
            _ = (Nat.factorial n : ℂ) * ∑ j, orbitalPair u j j x :=
              sum_perm_first (n := n) (fun j => orbitalPair u j j x)
            _ = _ := rfl

theorem integral_slaterDet_normSq {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (hI : ∀ i j, Integrable (fun x => conj (u i x) * u j x) μ)
    (hGram : ∀ i j, (∫ x, conj (u i x) * u j x ∂μ) = if i = j then 1 else 0)
    (x : E) :
    (∫ y : Fin n → E, Complex.normSq (slaterDet u (Fin.cons x y))
          ∂(Measure.pi (fun _ : Fin n => μ))) =
      (Nat.factorial n : ℝ) * ∑ j, Complex.normSq (u j x) := by
  have hc := integral_slaterDet_conj_mul (μ := μ) u hI hGram x
  simp_rw [← Complex.normSq_eq_conj_mul_self] at hc
  rw [integral_complex_ofReal] at hc
  exact_mod_cast hc

/-- Density normalization: multiplying the first marginal by N leaves the sum of
orbital densities, for the exact product measure (not a discretization). -/
theorem normalizedSlater_first_density {n : ℕ} (u : Fin (n+1) → E → ℂ)
    (hI : ∀ i j, Integrable (fun x => conj (u i x) * u j x) μ)
    (hGram : ∀ i j, (∫ x, conj (u i x) * u j x ∂μ) = if i = j then 1 else 0)
    (x : E) :
    ((n+1 : ℕ) : ℝ) *
      (∫ y : Fin n → E, Complex.normSq (normalizedSlater u (Fin.cons x y))
          ∂(Measure.pi (fun _ : Fin n => μ))) = ∑ j, Complex.normSq (u j x) := by
  have ht : 0 ≤ (Nat.factorial (n+1) : ℝ) := by positivity
  simp_rw [normalizedSlater, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal,
    Real.mul_self_sqrt ht]
  rw [integral_const_mul, integral_slaterDet_normSq u hI hGram x, Nat.factorial_succ]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hn, hs] <;> ring

end FermionicReservoir
