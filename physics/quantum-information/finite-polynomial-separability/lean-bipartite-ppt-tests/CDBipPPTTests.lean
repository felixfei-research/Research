import CDBipSpectralTests

open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open Complex Matrix

def rePoly {I : Type*} (p : MvPolynomial I ℂ) : MvPolynomial I ℝ :=
  ∑ i∈p.support, MvPolynomial.monomial i (MvPolynomial.coeff i p).re

theorem rePoly_eval {I : Type*} [Fintype I] (p : MvPolynomial I ℂ) (x : I→ℝ) :
    MvPolynomial.eval x (rePoly p) =
      (MvPolynomial.eval₂ (RingHom.id ℂ) (fun i=>(x i:ℂ)) p).re := by
  classical
  rw [MvPolynomial.eval₂_eq']
  simp only [rePoly,map_sum,MvPolynomial.eval_monomial,←Finsupp.prod_pow,
    Complex.re_sum,RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hP : (i.prod fun j k=>((x j:ℝ):ℂ)^k) = ((i.prod fun j k=>x j^k:ℝ):ℂ) := by
    unfold Finsupp.prod
    push_cast
    rfl
  rw [hP,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def genericMat (I : Type*) : Matrix I I (MvPolynomial (MatrixCoord I) ℂ) :=
  fun i j => MvPolynomial.X ((i,j),false)+MvPolynomial.C Complex.I*MvPolynomial.X ((i,j),true)

def psdTest {I : Type*} [Fintype I] [DecidableEq I] (j : ℕ) : MvPolynomial (MatrixCoord I) ℝ :=
  rePoly (((-genericMat I).charpoly).coeff j)

theorem eval_psdTest {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (j : ℕ) :
    MvPolynomial.eval (coords A) (psdTest j)=(((-A).charpoly).coeff j).re := by
  let f := MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i : MatrixCoord I=>(coords A i:ℂ))
  have he : (genericMat I).map f=A := by
    ext k l
    change f (genericMat I k l)=A k l
    simp [genericMat,f,coords]
    simpa only [mul_comm] using Complex.re_add_im (A k l)
  have hc : ((-genericMat I).map f).charpoly=((-genericMat I).charpoly).map f :=
    Matrix.charpoly_map _ f
  have hn : (-genericMat I).map f= -A := by
    ext k l
    change f (-(genericMat I k l))= -(A k l)
    rw [map_neg]
    exact congrArg (fun M : Matrix I I ℂ=>-(M k l)) he
  rw [hn] at hc
  rw [psdTest,rePoly_eval,hc,Polynomial.coeff_map]
  rfl

def ptr {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) : Matrix (PairIdx r s) (PairIdx r s) ℂ :=
  fun i j=>A (i.1,j.2) (j.1,i.2)

def ptrCoord {r s : ℕ} (i : MatrixCoord (PairIdx r s)) : MatrixCoord (PairIdx r s) :=
  (((i.1.1.1,i.1.2.2),(i.1.2.1,i.1.1.2)),i.2)

theorem eval_ptr_rename {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ)
    (p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ) :
    MvPolynomial.eval (coords A) (MvPolynomial.rename ptrCoord p) =
      MvPolynomial.eval (coords (ptr A)) p := by
  rw [MvPolynomial.eval_rename]
  rfl

theorem ptr_hermitian {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ}
    (hA : A.IsHermitian) : (ptr A).IsHermitian := by
  ext i j
  exact congrArg (fun M : Matrix (PairIdx r s) (PairIdx r s) ℂ=>M (i.1,j.2) (j.1,i.2)) hA

def pptTests (r s : ℕ) : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ) :=
  (Finset.range (Fintype.card (PairIdx r s))).image psdTest ∪
    (Finset.range (Fintype.card (PairIdx r s))).image (fun j=>MvPolynomial.rename ptrCoord (psdTest j))

theorem pptTests_exact {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ}
    (hA : A.IsHermitian) :
    (∀ p∈pptTests r s, 0≤MvPolynomial.eval (coords A) p) ↔ A.PosSemidef ∧ (ptr A).PosSemidef := by
  rw [hermitian_psd_charpoly_criterion A hA,hermitian_psd_charpoly_criterion _ (ptr_hermitian hA)]
  constructor
  · intro h
    constructor
    · intro j hj
      rw [←eval_psdTest]
      exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
    · intro j hj
      have H := h (MvPolynomial.rename ptrCoord (psdTest j))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
      rw [eval_ptr_rename,eval_psdTest] at H
      exact H
  · rintro ⟨h,h'⟩ p hp
    rcases Finset.mem_union.mp hp with h1|h2
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h1
      rw [eval_psdTest]
      exact h j (Finset.mem_range.mp hj)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h2
      rw [eval_ptr_rename,eval_psdTest]
      exact h' j (Finset.mem_range.mp hj)

#print axioms pptTests_exact
end CDBipartite
