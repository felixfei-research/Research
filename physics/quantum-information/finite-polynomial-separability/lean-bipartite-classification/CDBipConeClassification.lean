import CDBipCone
import CDBipHomogeneous
import CDBipUnitary

open Matrix Set Complex
open scoped BigOperators ComplexOrder Kronecker
noncomputable section
namespace CDBipartite

def HasInvariantHomogeneousConeTests (r s : ℕ) : Prop :=
  ∃ P : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ),
    (∀ p∈P, (∃ d, p.IsHomogeneous d) ∧ localInvariant p) ∧
    ∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, A.IsHermitian →
      (A∈sepCone r s ↔ ∀ p∈P,0≤MvPolynomial.eval (coords A) p)

theorem cone_tests_to_density_tests {r s : ℕ} (h : HasInvariantHomogeneousConeTests r s) :
    HasDensityTests r s := by
  obtain ⟨P,_,hP⟩ := h
  exact ⟨P,fun A hA=>(density_sepCone_iff hA).symm.trans (hP A hA.1.1)⟩

theorem swapCone_iff {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
    swapFactors A∈sepCone s r ↔ A∈sepCone r s := by
  constructor
  · rintro ⟨d,hd,B,hB,hEq⟩
    refine ⟨d,hd,swapFactors B,swap_sep hB,?_⟩
    exact (congrArg (swapFactors (r:=s) (s:=r)) hEq).trans (map_smul swapFactors d B)
  · rintro ⟨d,hd,B,hB,rfl⟩
    exact ⟨d,hd,swapFactors B,swap_sep hB,map_smul swapFactors d B⟩

def swapCoord {r s : ℕ} (i : MatrixCoord (PairIdx s r)) : MatrixCoord (PairIdx r s) :=
  ((i.1.1.swap,i.1.2.swap),i.2)

theorem eval_swap_rename {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ)
    (p : MvPolynomial (MatrixCoord (PairIdx s r)) ℝ) :
    MvPolynomial.eval (coords A) (MvPolynomial.rename swapCoord p) =
      MvPolynomial.eval (coords (swapFactors A)) p := by
  rw [MvPolynomial.eval_rename]
  rfl

theorem swap_local_conj {r s : ℕ}
    (U : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (V : Matrix (Fin (s+1)) (Fin (s+1)) ℂ)
    (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
    swapFactors ((U⊗ₖV)*A*(U⊗ₖV).conjTranspose) =
      (V⊗ₖU)*swapFactors A*(V⊗ₖU).conjTranspose := by
  have hb : Function.Bijective (Prod.swap : PairIdx s r→PairIdx r s) :=
    (Equiv.prodComm _ _).bijective
  have hK : (U⊗ₖV).submatrix Prod.swap Prod.swap=V⊗ₖU := by
    ext i j
    change U i.2 j.2 * V i.1 j.1=V i.1 j.1*U i.2 j.2
    exact mul_comm _ _
  change (((U⊗ₖV)*A)*(U⊗ₖV).conjTranspose).submatrix Prod.swap Prod.swap=_
  rw [Matrix.submatrix_mul (he₂:=hb),Matrix.submatrix_mul (he₂:=hb),
    ←Matrix.conjTranspose_submatrix,hK]
  rfl

theorem localInvariant_rename_swap {r s : ℕ} {p : MvPolynomial (MatrixCoord (PairIdx s r)) ℝ}
    (h : localInvariant p) : localInvariant (MvPolynomial.rename swapCoord p) := by
  intro U V hU hV A
  rw [eval_swap_rename,eval_swap_rename,swap_local_conj]
  exact h V U hV hU (swapFactors A)

theorem cone_tests_swap {r s : ℕ} (h : HasInvariantHomogeneousConeTests r s) :
    HasInvariantHomogeneousConeTests s r := by
  classical
  obtain ⟨P,hInv,hP⟩ := h
  refine ⟨P.image (MvPolynomial.rename swapCoord),?_ ,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨d,hd⟩,hlocal⟩ := hInv q hq
    exact ⟨⟨d,hd.rename_isHomogeneous⟩,localInvariant_rename_swap hlocal⟩
  · intro A hA
    have hh : (swapFactors A : Matrix (PairIdx r s) (PairIdx r s) ℂ).IsHermitian :=
      hA.submatrix Prod.swap
    rw [←swapCone_iff A,hP _ hh]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_swap_rename]
      exact h q hq
    · intro h q hq
      rw [←eval_swap_rename]
      exact h _ (Finset.mem_image_of_mem _ hq)

theorem degenerate_left_cone_psd (s : ℕ) {A : Matrix (PairIdx 0 s) (PairIdx 0 s) ℂ} :
    A∈sepCone 0 s ↔ A.PosSemidef := by
  constructor
  · exact fun h=>(cone_PPT_necessary h).1
  · intro hA
    by_cases h0 : A=0
    · rw [h0]
      exact zero_sepCone 0 s
    let d := A.trace.re
    obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp hA.trace_nonneg
    have ht : (d:ℂ)=A.trace := by
      apply Complex.ext
      · rfl
      · exact hi
    have hd : 0<d := by
      apply lt_of_le_of_ne hn
      intro he
      apply h0
      apply hA.trace_eq_zero_iff.mp
      rw [←ht]
      change (A.trace.re:ℂ)=0
      rw [←he,Complex.ofReal_zero]
    let B := d⁻¹ • A
    have hB : density B := by
      refine ⟨hA.smul (inv_nonneg.mpr hd.le),?_⟩
      rw [show B=d⁻¹ • A by rfl,Matrix.trace_smul,←ht,Complex.real_smul,Complex.ofReal_inv,
        inv_mul_cancel₀ (by exact_mod_cast hd.ne')]
    exact ⟨d,hd.le,B,sep_degenerate_left s hB,by simp [B,smul_smul,hd.ne']⟩

theorem degenerate_left_cone_tests (s : ℕ) : HasInvariantHomogeneousConeTests 0 s := by
  classical
  let P : Finset (MvPolynomial (MatrixCoord (PairIdx 0 s)) ℝ) :=
    (Finset.range (Fintype.card (PairIdx 0 s))).image psdTest
  refine ⟨P,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hj' := Finset.mem_range.mp hj
    refine ⟨⟨Fintype.card (PairIdx 0 s)-j,psdTest_homogeneous j _ (by omega)⟩,?_⟩
    intro U V hU hV A
    exact psdTest_conj_invariant A _ (kron_unitary U V hU hV) j
  · intro A hA
    rw [degenerate_left_cone_psd,hermitian_psd_charpoly_criterion A hA]
    constructor
    · intro h p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_psdTest]
      exact h j (Finset.mem_range.mp hj)
    · intro h j hj
      rw [←eval_psdTest]
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

theorem bipartite_invariant_homogeneous_cone_classification (r s : ℕ)
    (hPH22 : LowDimTransposeSufficiency 1) (hPH23 : LowDimTransposeSufficiency 2) :
    HasInvariantHomogeneousConeTests r s ↔ r*s≤2 := by
  constructor
  · intro H
    exact ((bipartite_trace_one_classification r s hPH22 hPH23).2).mp (cone_tests_to_density_tests H)
  · intro h
    by_cases hr : r=0
    · subst r; exact degenerate_left_cone_tests s
    by_cases hs : s=0
    · subst s; exact cone_tests_swap (degenerate_left_cone_tests r)
    have low (s : ℕ) (hs : s=1∨s=2) (hP : LowDimTransposeSufficiency s) :
        HasInvariantHomogeneousConeTests 1 s :=
      ⟨pptTests 1 s, fun _ hp=>⟨pptTests_homogeneous hp,pptTests_localInvariant hp⟩,
        lowdim_cone_ppt_tests s hs hP⟩
    by_cases hr1 : r=1
    · subst r
      have h0 : s≤2 := by simpa using h
      have hCase : s=1 ∨ s=2 := by omega
      rcases hCase with h1|h2 <;> subst s
      · exact low 1 (Or.inl rfl) hPH22
      · exact low 2 (Or.inr rfl) hPH23
    · have hs1 : s=1 := by
        by_contra! hns
        have ra : 2≤r := by omega
        have sa : 2≤s := by omega
        have H := Nat.mul_le_mul ra sa
        omega
      subst s
      have r2 : r=2 := by simp at h; omega
      subst r
      exact cone_tests_swap (low 2 (Or.inr rfl) hPH23)

#print axioms bipartite_invariant_homogeneous_cone_classification
end CDBipartite
