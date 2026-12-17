import PPTDensityFullBridge24
import ChenDokovicReplay
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace ChenDokovic
open scoped Matrix ComplexOrder
open Polynomial

theorem coeff_nonneg_product_positive_roots24 {ι : Type*} [Fintype ι]
    (e : ι → ℝ) (he : ∀ i, e i ≤ 0) (k : ℕ) :
    0 ≤ (∏ i, (X - C (e i)) : ℝ[X]).coeff k := by
  classical
  suffices ∀ (s : Finset ι) (k : ℕ),
      0 ≤ (∏ i ∈ s, (X - C (e i)) : ℝ[X]).coeff k by exact this _ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa [Polynomial.coeff_one] using (show (0:ℝ) ≤ if k=0 then 1 else 0 by split <;> norm_num)
  | insert i s hi IH =>
    intro k
    rw [Finset.prod_insert hi,Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg _ (IH p.2)
    rw [sub_eq_add_neg, ← map_neg, Polynomial.coeff_add,Polynomial.coeff_X,
      Polynomial.coeff_C]
    apply add_nonneg
    · split <;> norm_num
    · split
      · exact neg_nonneg.mpr (he i)
      · exact le_rfl

theorem monic_eval_pos_of_nonneg_coeff24 (P : ℝ[X]) (hm : P.Monic)
    (h : ∀ i, 0 ≤ P.coeff i) (x : ℝ) (hx : 0<x) :
    0 < P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  have hsum := Finset.single_le_sum
    (f := fun k => P.coeff k*x^k)
    (fun k _ => mul_nonneg (h k) (pow_nonneg hx.le k))
    (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree))
  apply lt_of_lt_of_le _ hsum
  change 0 < P.coeff P.natDegree * x ^ P.natDegree
  rw [Polynomial.coeff_natDegree,hm.leadingCoeff,one_mul]
  positivity

theorem psd_iff_nonneg_charpoly_neg_coeff24 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    A.PosSemidef ↔ ∀ k : Fin (Fintype.card ι+1), 0 ≤ ((-A).charpoly.coeff k).re := by
  classical
  have hH : (-A).IsHermitian := ha.neg
  let e := hH.eigenvalues
  let P : ℝ[X] := ∏ i, (X-C (e i))
  have hP : P.map Complex.ofRealHom = (-A).charpoly := by
    rw [hH.charpoly_eq]
    simp [P,e,Polynomial.map_prod]
  have he (k : ℕ) : ((-A).charpoly.coeff k).re = P.coeff k := by
    rw [← hP, Polynomial.coeff_map]
    rfl
  have hp : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
    Polynomial.monic_X_sub_C (e i)
  have hd : P.natDegree = Fintype.card ι := by
    have hh := Matrix.charpoly_natDegree_eq_dim (-A)
    rw [← hP, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hh
    exact hh
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((-e i : ℝ):ℂ))
  have hspec : A = U * D * Uᴴ := by
    have hh := congrArg Neg.neg hH.spectral_theorem
    change -(-A) = -(U * Matrix.diagonal (fun i => (e i : ℂ)) * Uᴴ) at hh
    rw [neg_neg] at hh
    rw [hh,← neg_mul,← mul_neg U,Matrix.diagonal_neg]
    simp [D]
  constructor
  · intro h k
    rw [he]
    apply coeff_nonneg_product_positive_roots24 e _ k
    intro i
    have ha' : (Uᴴ*A*U).PosSemidef := h.conjTranspose_mul_mul_same _
    have huu : Uᴴ*U=1 := unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hmul : Uᴴ*A*U = D := by
      calc
        _ = Uᴴ * (U * D * Uᴴ) * U := congrArg (fun V => Uᴴ * V * U) hspec
        _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,huu,Matrix.one_mul,
          Matrix.mul_assoc,huu,Matrix.mul_one]
    rw [hmul] at ha'
    have hz := Matrix.posSemidef_diagonal_iff.mp ha' i
    have hz' : 0 ≤ -e i := RCLike.ofReal_nonneg.mp hz
    linarith
  · intro h
    have hc (k : ℕ) : 0 ≤ P.coeff k := by
      by_cases hk : k < Fintype.card ι+1
      · rw [← he]
        exact h ⟨k,hk⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<k)]
    have hh (i : ι) : e i ≤ 0 := by
      by_contra! hi
      have hp' := monic_eval_pos_of_nonneg_coeff24 P hp hc (e i) hi
      have hz : P.eval (e i) = 0 := by
        simp only [P,Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp
      exact hp'.ne' hz
    rw [hspec]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    apply Matrix.PosSemidef.diagonal
    intro i
    exact RCLike.ofReal_nonneg.mpr (neg_nonneg.mpr (hh i))

#print axioms psd_iff_nonneg_charpoly_neg_coeff24
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

noncomputable def mvRealPart24 {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

theorem mvRealPart24_eval {σ : Type*} (p : MvPolynomial σ ℂ) (a : σ → ℝ) :
    MvPolynomial.eval a (mvRealPart24 p) =
      (MvPolynomial.eval (fun i => (a i : ℂ)) p).re := by
  classical
  conv_rhs => rw [p.as_sum]
  rw [mvRealPart24,MvPolynomial.eval_sum,MvPolynomial.eval_sum]
  simp only [MvPolynomial.eval_monomial,Complex.re_sum,← Complex.ofReal_pow,Finsupp.prod]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_prod, Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]


#print axioms mvRealPart24_eval
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def physicalEntryPoly24 (i j : Fin 2 × ι) :
    MvPolynomial (EntryIndex24 (Fin 2 × ι)) ℂ :=
  MvPolynomial.X (true,(i,j)) +
    MvPolynomial.C Complex.I * MvPolynomial.X (false,(i,j))

theorem physicalEntryPoly24_eval (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (i j : Fin 2 × ι) :
    MvPolynomial.eval (fun k => (entryCoord24 M k : ℂ)) (physicalEntryPoly24 i j) = M i j := by
  rw [physicalEntryPoly24]
  simp only [map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,entryCoord24,if_true,Bool.false_eq_true,if_false]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

noncomputable def symbolicAlicePT24 (ι : Type*) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) (MvPolynomial (EntryIndex24 (Fin 2 × ι)) ℂ) :=
  Matrix.fromBlocks
    (fun i j => physicalEntryPoly24 (0,i) (0,j))
    (fun i j => physicalEntryPoly24 (1,i) (0,j))
    (fun i j => physicalEntryPoly24 (0,i) (1,j))
    (fun i j => physicalEntryPoly24 (1,i) (1,j))

theorem symbolicAlicePT24_eval (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    (symbolicAlicePT24 ι).map (MvPolynomial.eval (fun k => (entryCoord24 M k : ℂ))) =
      alicePTBlocks24 (productToBlock24 M) := by
  ext i j
  cases i <;> cases j <;> apply physicalEntryPoly24_eval

noncomputable def pptWeakPoly24 (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    MvPolynomial (EntryIndex24 (Fin 2 × ι)) ℝ :=
  mvRealPart24 ((-(symbolicAlicePT24 ι)).charpoly.coeff k)

theorem pptWeakPoly24_eval (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) (k : ℕ) :
    MvPolynomial.eval (entryCoord24 M) (pptWeakPoly24 ι k) =
      ((-(alicePTBlocks24 (productToBlock24 M))).charpoly.coeff k).re := by
  rw [pptWeakPoly24,mvRealPart24_eval,← Polynomial.coeff_map,← Matrix.charpoly_map]
  have he : (-(symbolicAlicePT24 ι)).map (MvPolynomial.eval (fun j => (entryCoord24 M j : ℂ))) =
      -(alicePTBlocks24 (productToBlock24 M)) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.neg_apply,map_neg]
    exact congrArg (fun T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ => -(T i j))
      (symbolicAlicePT24_eval M)
  rw [he]

theorem alicePTBlocks24_hermitian (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (h : M.IsHermitian) : (alicePTBlocks24 M).IsHermitian := by
  rw [hermitian_aliceBlockForm24 M h]
  change (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₂₁ M.toBlocks₂₁ᴴ M.toBlocks₂₂).IsHermitian
  have h₁ : M.toBlocks₁₁.IsHermitian := h.submatrix Sum.inl
  have h₂ : M.toBlocks₂₂.IsHermitian := h.submatrix Sum.inr
  change (Matrix.fromBlocks _ _ _ _)ᴴ = _
  rw [Matrix.fromBlocks_conjTranspose,h₁.eq,h₂.eq,Matrix.conjTranspose_conjTranspose]

theorem hasFiniteSeparableTests_two_by_small24 {n : ℕ} [NeZero n] (hn : n ≤ 3) :
    HasFiniteSeparableTests24 (Fin 2) (Fin n) := by
  refine ⟨Fintype.card (Fin n ⊕ Fin n)+1,fun k => pptWeakPoly24 (Fin n) k,?_⟩
  intro M hM ht
  rw [separable_iff_ppt_phys_2xn24 hn M hM ht]
  have hH : (alicePTBlocks24 (productToBlock24 M)).IsHermitian :=
    alicePTBlocks24_hermitian _ (hM.isHermitian.submatrix _)
  rw [psd_iff_nonneg_charpoly_neg_coeff24 _ hH]
  simp_rw [pptWeakPoly24_eval]

theorem hasFiniteSeparableTests_two_qubit24 : HasFiniteSeparableTests24 (Fin 2) (Fin 2) :=
  hasFiniteSeparableTests_two_by_small24 (by decide)

theorem hasFiniteSeparableTests_qubit_qutrit24 : HasFiniteSeparableTests24 (Fin 2) (Fin 3) :=
  hasFiniteSeparableTests_two_by_small24 (by decide)

#print axioms hasFiniteSeparableTests_two_qubit24
#print axioms hasFiniteSeparableTests_qubit_qutrit24
end
end ChenDokovic

namespace ChenDokovic
open scoped Matrix BigOperators ComplexOrder

theorem separable_fin_one24 (n : ℕ) (M : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ)
    (hM : M.PosSemidef) (ht : M.trace=1) : M ∈ separableStates (Fin 1) (Fin n) := by
  classical
  let H := hM.isHermitian
  let U : Matrix (Fin 1 × Fin n) (Fin 1 × Fin n) ℂ := H.eigenvectorUnitary
  let e := H.eigenvalues
  let v (j : Fin 1 × Fin n) (i : Fin n) : ℂ := U (0,i) j
  let Z (j : Fin 1 × Fin n) := rankOne (productVector (1 : Fin 1 → ℂ) (v j))
  have hU : Uᴴ*U=1 := unitary.coe_star_mul_self H.eigenvectorUnitary
  have ht' : ∑ i, e i = 1 := by
    have h := H.trace_eq_sum_eigenvalues
    change M.trace=∑ i, (e i : ℂ) at h
    rw [ht,← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  have hv (j) : UnitVector (v j) := by
    have h := congrFun₂ hU j j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_pos rfl] at h
    change (∑ k : Fin 1 × Fin n, star (U k j) * U k j) = 1 at h
    have he (k : Fin 1 × Fin n) : star (U k j) * U k j = (Complex.normSq (U k j) : ℂ) :=
      (mul_comm _ _).trans (Complex.mul_conj _)
    simp_rw [he,← Complex.ofReal_sum,Fintype.sum_prod_type,Fin.sum_univ_one] at h
    exact_mod_cast h
  have hZ (j : Fin 1 × Fin n) : Z j ∈ productProjectors (Fin 1) (Fin n) := by
    refine ⟨1,v j,?_,hv j,rfl⟩
    simp [UnitVector,Fin.sum_univ_one]
  apply mem_convexHull_of_exists_fintype e Z hM.eigenvalues_nonneg ht' hZ
  rw [H.spectral_theorem]
  ext i k
  have hi : i.1=0 := Subsingleton.elim _ _
  have hk : k.1=0 := Subsingleton.elim _ _
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul, Z,rankOne,productVector,Pi.one_apply,one_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hi' : (0,i.2)=i := Prod.ext hi.symm rfl
  have hk' : (0,k.2)=k := Prod.ext hk.symm rfl
  have hvi : v j i.2 = U i j := by dsimp only [v]; rw [hi']
  have hvk : v j k.2 = U k j := by dsimp only [v]; rw [hk']
  rw [hvi,hvk]
  change (e j : ℂ) * (U i j * star (U k j)) =
    U i j * (e j : ℂ) * star (U k j)
  ring

theorem hasFiniteSeparableTests_fin_one24 (n : ℕ) : HasFiniteSeparableTests24 (Fin 1) (Fin n) := by
  refine ⟨0,Fin.elim0,?_⟩
  intro M hM htr
  exact ⟨fun _ j => Fin.elim0 j, fun _ => separable_fin_one24 n M hM htr⟩

theorem hasFiniteSeparableTests_bipartite_iff24 (m n : ℕ) (hm : 0<m) (hn : 0<n) :
    HasFiniteSeparableTests24 (Fin m) (Fin n) ↔ (m-1)*(n-1) ≤ 2 := by
  constructor
  · intro h
    by_contra! hlarge
    exact bipartite_hasNoFiniteSeparableTests24 m n hlarge h
  · intro hs
    have aux (m n : ℕ) (hm : 0<m) (hmn : m ≤ n) (hs : (m-1)*(n-1) ≤ 2) :
        HasFiniteSeparableTests24 (Fin m) (Fin n) := by
      by_cases h : m=1
      · subst m; exact hasFiniteSeparableTests_fin_one24 n
      have hm₂ : 2≤m := by omega
      have h₂ : (m-1)*2 ≤ 2 := by
        by_cases hn₂ : n≤2
        · have hh : m=2 := by omega
          simp [hh]
        · have hh : 2 ≤ n-1 := by omega
          exact (Nat.mul_le_mul_left (m-1) hh).trans hs
      have hm' : m=2 := by omega
      subst m
      have hn₃ : n≤3 := by simp at hs; omega
      letI : NeZero n := ⟨by omega⟩
      exact hasFiniteSeparableTests_two_by_small24 hn₃
    rcases le_total m n with hmn | hnm
    · exact aux m n hm hmn hs
    · apply hasFiniteSeparableTests_of_swap24
      exact aux n m hn hnm (by simpa [Nat.mul_comm] using hs)

#print axioms hasFiniteSeparableTests_bipartite_iff24
end ChenDokovic
