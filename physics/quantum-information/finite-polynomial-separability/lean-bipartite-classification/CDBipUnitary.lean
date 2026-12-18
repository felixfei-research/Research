import CDBipPPTTests
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix Complex
open scoped BigOperators Kronecker
noncomputable section
namespace CDBipartite

def conjEntries {I : Type*} (V : Matrix I I ℂ) : Matrix I I ℂ := V.map (starRingEnd ℂ)

theorem kron_conjTranspose {I J : Type*} (U : Matrix I I ℂ) (V : Matrix J J ℂ) :
    (U ⊗ₖ V).conjTranspose = U.conjTranspose ⊗ₖ V.conjTranspose := by
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.kronecker,Matrix.kroneckerMap,StarMul.star_mul,mul_comm]

theorem kron_unitary {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : Matrix I I ℂ) (V : Matrix J J ℂ)
    (hU : U.conjTranspose * U=1) (hV : V.conjTranspose * V=1) :
    (U⊗ₖV).conjTranspose*(U⊗ₖV)=1 := by
  rw [kron_conjTranspose,←mul_kronecker_mul,hU,hV,one_kronecker_one]

theorem conjEntries_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U.conjTranspose*U=1) :
    (conjEntries U).conjTranspose * conjEntries U=1 := by
  have h := congrArg (fun A : Matrix I I ℂ => A.map (starRingEnd ℂ)) hU
  change (starRingEnd ℂ).mapMatrix (Uᴴ*U) = (starRingEnd ℂ).mapMatrix 1 at h
  rw [map_mul,map_one] at h
  have hc : (starRingEnd ℂ).mapMatrix Uᴴ = (conjEntries U).conjTranspose := by
    ext i j
    change star (star (U j i)) = star (star (U j i))
    rfl
  rw [hc] at h
  exact h

def pairedSwitch (r s : ℕ) : (PairIdx r s×PairIdx r s) ≃ (PairIdx r s×PairIdx r s) where
  toFun k := ((k.1.1,k.2.2),(k.2.1,k.1.2))
  invFun k := ((k.1.1,k.2.2),(k.2.1,k.1.2))
  left_inv x := rfl
  right_inv x := rfl

theorem ptr_kron_sandwich {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ)
    (U W : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (V Z : Matrix (Fin (s+1)) (Fin (s+1)) ℂ) :
    ptr (((U⊗ₖV)*A)*(W⊗ₖZ)) = ((U⊗ₖZᵀ)*ptr A)*(W⊗ₖVᵀ) := by
  ext i j
  change (((U⊗ₖV)*A)*(W⊗ₖZ)) (i.1,j.2) (j.1,i.2) = (((U⊗ₖZᵀ)*ptr A)*(W⊗ₖVᵀ)) i j
  simp only [Matrix.mul_apply,Matrix.kronecker,Matrix.kroneckerMap,Matrix.transpose_apply,ptr,
    Finset.sum_mul]
  let L := fun k : PairIdx r s×PairIdx r s =>
    (U i.1 k.2.1 * V j.2 k.2.2) * A k.2 k.1 * (W k.1.1 j.1 * Z k.1.2 i.2)
  let R := fun k : PairIdx r s×PairIdx r s =>
    (U i.1 k.2.1 * Z k.2.2 i.2) * A (k.2.1,k.1.2) (k.1.1,k.2.2) *
      (W k.1.1 j.1 * V j.2 k.1.2)
  change (∑ x,∑ y,L (x,y))=(∑ x,∑ y,R (x,y))
  rw [←Fintype.sum_prod_type L,←Fintype.sum_prod_type R]
  apply Fintype.sum_equiv (pairedSwitch r s)
  intro k
  change U i.1 k.2.1 * V j.2 k.2.2 * A k.2 k.1 * (W k.1.1 j.1 * Z k.1.2 i.2) =
    U i.1 k.2.1 * Z k.1.2 i.2 * A k.2 k.1 * (W k.1.1 j.1 * V j.2 k.2.2)
  ring

theorem ptr_local_conjugacy {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ)
    (U : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (V : Matrix (Fin (s+1)) (Fin (s+1)) ℂ) :
    ptr (((U⊗ₖV)*A)*(U⊗ₖV).conjTranspose) =
      (((U⊗ₖconjEntries V)*ptr A)*(U⊗ₖconjEntries V).conjTranspose) := by
  rw [kron_conjTranspose,ptr_kron_sandwich,kron_conjTranspose]
  have hL : V.conjTranspose.transpose=conjEntries V := by
    ext i j
    change star (V i j) = star (V i j)
    rfl
  have hR : V.transpose=(conjEntries V).conjTranspose := by
    ext i j
    change V j i=star (star (V j i))
    rw [star_star]
  rw [hL,hR]

theorem psdTest_conj_invariant {I : Type*} [Fintype I] [DecidableEq I]
    (A U : Matrix I I ℂ) (hU : U.conjTranspose*U=1) (j : ℕ) :
    MvPolynomial.eval (coords (U*A*U.conjTranspose)) (psdTest j) =
      MvPolynomial.eval (coords A) (psdTest j) := by
  rw [eval_psdTest,eval_psdTest]
  have hc : (-(U*A*U.conjTranspose)).charpoly = (-A).charpoly := by
    rw [←Matrix.neg_mul,←Matrix.mul_neg,Matrix.charpoly_mul_comm,←mul_assoc,hU,one_mul]
  rw [hc]

def localInvariant {r s : ℕ} (p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ) : Prop :=
  ∀ (U : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (V : Matrix (Fin (s+1)) (Fin (s+1)) ℂ),
    U.conjTranspose * U=1 → V.conjTranspose * V=1 →
    ∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ,
      MvPolynomial.eval (coords ((U⊗ₖV)*A*(U⊗ₖV).conjTranspose)) p =
      MvPolynomial.eval (coords A) p

theorem pptTests_localInvariant {r s : ℕ} {p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ}
    (hp : p∈pptTests r s) : localInvariant p := by
  intro U V hU hV A
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact psdTest_conj_invariant A _ (kron_unitary U V hU hV) j
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    rw [eval_ptr_rename,eval_ptr_rename,ptr_local_conjugacy]
    exact psdTest_conj_invariant (ptr A) _ (kron_unitary U (conjEntries V) hU (conjEntries_unitary V hV)) j

#print axioms pptTests_localInvariant
end CDBipartite
