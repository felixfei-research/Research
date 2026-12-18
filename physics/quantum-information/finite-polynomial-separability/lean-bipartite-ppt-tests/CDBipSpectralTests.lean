import CDBipHeadline
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open scoped BigOperators ComplexOrder
noncomputable section
open Polynomial Complex Matrix
open scoped Polynomial
namespace CDBipartite

theorem coeff_product_positive_factors {I : Type*} (a : I→ℝ) (S : Finset I)
    (ha : ∀ i∈S,0≤a i) (j : ℕ) :
    0≤((∏ i∈S, (X+C (a i) : ℝ[X]))).coeff j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split_ifs <;> positivity
  | @insert i S hi ih =>
    have hai := ha i (Finset.mem_insert_self ..)
    rw [Finset.prod_insert hi,coeff_mul]
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · simp only [coeff_add,coeff_X,coeff_C]
      apply add_nonneg <;> split_ifs <;> positivity
    · exact ih (fun l hl=>ha l (Finset.mem_insert_of_mem hl)) k.2

theorem eval_pos_of_nonneg_coeff_monic {p : ℝ[X]} (hm : p.Monic)
    (hc : ∀ j, 0≤p.coeff j) {x : ℝ} (hx : 0<x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
    (fun j _=>mul_nonneg (hc j) (pow_nonneg hx.le _))
  exact ⟨p.natDegree,Finset.mem_range.mpr (Nat.lt_succ_self _),by
    rw [coeff_natDegree,hm.leadingCoeff,one_mul]
    exact pow_pos hx _⟩

def spectralPoly {I : Type*} [Fintype I] (d : I→ℝ) : ℝ[X] := ∏ i, (X+C (d i))

theorem spectralPoly_monic {I : Type*} [Fintype I] (d : I→ℝ) : (spectralPoly d).Monic := by
  classical
  unfold spectralPoly
  simp_rw [←sub_neg_eq_add,←map_neg]
  exact monic_prod_X_sub_C (fun i=>-d i) Finset.univ

theorem spectralPoly_coeff_iff {I : Type*} [Fintype I] (d : I→ℝ) :
    (∀ j, 0≤(spectralPoly d).coeff j) ↔ ∀ i,0≤d i := by
  classical
  refine ⟨?_,?_⟩
  · intro h i
    by_contra! hi
    have hpos := eval_pos_of_nonneg_coeff_monic (spectralPoly_monic d) h (neg_pos.mpr hi)
    have h0 : (spectralPoly d).eval (-d i)=0 := by
      unfold spectralPoly
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [h0] at hpos
    exact (lt_irrefl _) hpos
  · intro h j
    exact coeff_product_positive_factors d Finset.univ (fun i _=>h i) j

theorem hermitian_psd_neg_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ i,0≤ - hA.neg.eigenvalues i := by
  constructor
  · intro ha i
    have h := ha.2 (⇑(hA.neg.eigenvectorBasis i))
    have hr := (Complex.nonneg_iff.mp h).1
    rw [hA.neg.eigenvalues_eq,Matrix.neg_mulVec,dotProduct_neg,map_neg,neg_neg]
    exact hr
  · intro h
    let U := (hA.neg.eigenvectorUnitary : Matrix I I ℂ)
    let D := Matrix.diagonal (fun i=>((-hA.neg.eigenvalues i:ℝ):ℂ))
    have hd : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i=>Complex.nonneg_iff.mpr (by simpa using h i))
    have hU := hd.mul_mul_conjTranspose_same U
    have hSpec := hA.neg.spectral_theorem
    have hEq : U*D*U.conjTranspose=A := by
      rw [←neg_neg A, hSpec]
      have he : D = -Matrix.diagonal (fun i=>((hA.neg.eigenvalues i:ℝ):ℂ)) := by
        rw [Matrix.diagonal_neg]
        congr 1
        funext i
        simp [D]
      rw [he,mul_neg,neg_mul]
      rfl
    exact hEq ▸ hU

theorem hermitian_psd_charpoly_criterion {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ j < Fintype.card I, 0≤(((-A).charpoly).coeff j).re := by
  let d := fun i=> -hA.neg.eigenvalues i
  have hEq : (-A).charpoly = (spectralPoly d).map Complex.ofRealHom := by
    rw [hA.neg.charpoly_eq]
    simp [spectralPoly,d,sub_eq_add_neg,Polynomial.map_prod]
  have hcoeff (j : ℕ) : (((-A).charpoly).coeff j).re = (spectralPoly d).coeff j := by
    rw [hEq,coeff_map]
    rfl
  simp_rw [hcoeff]
  have hNM : (spectralPoly d).natDegree=Fintype.card I := by
    rw [←natDegree_map_eq_of_injective (f:=Complex.ofRealHom) Complex.ofReal_injective,←hEq]
    exact Matrix.charpoly_natDegree_eq_dim _
  have hBound : (∀ j < Fintype.card I, 0≤(spectralPoly d).coeff j) ↔
      ∀ j, 0≤(spectralPoly d).coeff j := by
    refine ⟨?_,fun H j _=>H j⟩
    intro H j
    rcases lt_trichotomy j (Fintype.card I) with hlt|heq|hgt
    · exact H j hlt
    · rw [heq,←hNM,coeff_natDegree,(spectralPoly_monic d).leadingCoeff]; positivity
    · rw [coeff_eq_zero_of_natDegree_lt (hNM.symm ▸ hgt)]
  rw [hBound,spectralPoly_coeff_iff]
  exact hermitian_psd_neg_spectrum A hA

#print axioms hermitian_psd_charpoly_criterion
end CDBipartite
