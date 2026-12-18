import CDBipDeleteTraceDensity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
set_option maxHeartbeats 800000
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def multiTensorMatrix (U : (i : P)→Matrix (Y i) (Y i) ℂ) : MultiMat Y :=
  fun x y=>∏ i,U i (x i) (y i)

def LocalOps := (i : P)→Matrix (Y i) (Y i) ℂ

def LocalUnitary (U : LocalOps Y) : Prop :=
  ∀ i, (U i).conjTranspose * U i = 1

def multiAction (U : LocalOps Y) (A : MultiMat Y) : MultiMat Y :=
  let T := multiTensorMatrix Y U
  T*A*T.conjTranspose

def restrictOps (U : LocalOps Y) : LocalOps (Retain Y) := fun i => U i.1

theorem deleted_matrix_phase (U : (i : P)→Matrix (Y i) (Y i) ℂ)
    (hU : ∀ i, (U i).conjTranspose*U i=1) :
    normSq (∏ i : Deletable Y, U i.1 (localPoint Y i.1) (localPoint Y i.1)) = 1 := by
  classical
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  haveI : Subsingleton (Y i.1) := deleted_subsingleton Y i.1 i.2
  let p := localPoint Y i.1
  have he := congrArg (fun M : Matrix (Y i.1) (Y i.1) ℂ=>M p p) (hU i.1)
  have he' : (U i.1).conjTranspose p p * U i.1 p p = 1 := by
    dsimp only at he
    rw [Matrix.mul_apply,Fintype.sum_subsingleton _ p] at he
    exact he.trans (@Matrix.one_apply_eq (Y i.1) ℂ
      (fun a b => Classical.propDecidable (a=b)) _ _ p)
  rw [Matrix.conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj] at he'
  exact_mod_cast he'

theorem deleteUnitTensor_formula (U : (i : P)→Matrix (Y i) (Y i) ℂ) :
    deleteUnitMatrix Y (multiTensorMatrix Y U) =
      ((∏ i : Deletable Y,U i.1 (localPoint Y i.1) (localPoint Y i.1)) : ℂ) •
        multiTensorMatrix (Retain Y) (fun i=>U i.1) := by
  ext x y
  let x' := (deleteUnitIndex Y).symm x
  let y' := (deleteUnitIndex Y).symm y
  change (∏ i,U i (x' i) (y' i)) =
    (∏ i : Deletable Y,U i.1 (localPoint Y i.1) (localPoint Y i.1)) * ∏ i : Active Y,U i.1 (x i) (y i)
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i=>2≤Fintype.card (Y i)) (fun i=>U i (x' i) (y' i)),mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [(deleted_subsingleton Y i.1 i.2).elim (x' i.1) (localPoint Y i.1),
      (deleted_subsingleton Y i.1 i.2).elim (y' i.1) (localPoint Y i.1)]
  · apply Finset.prod_congr rfl
    intro i _
    simp [x',y']

theorem deleteUnit_conjugation (U : LocalOps Y) (hU : LocalUnitary Y U) (A : MultiMat Y) :
    deleteUnitMatrix Y (multiAction Y U A) =
      multiAction (Retain Y) (restrictOps Y U) (deleteUnitMatrix Y A) := by
  unfold multiAction restrictOps
  let U' := multiTensorMatrix (Retain Y) (fun i=>U i.1)
  let c := ∏ i : Deletable Y,U i.1 (localPoint Y i.1) (localPoint Y i.1)
  have hC : c*star c=1 := (Complex.mul_conj c).trans (by rw [deleted_matrix_phase Y U hU,Complex.ofReal_one])
  let e := (deleteUnitIndex Y).symm
  have eq (M N : MultiMat Y) :
      deleteUnitMatrix Y (M*N)= deleteUnitMatrix Y M*deleteUnitMatrix Y N :=
    Matrix.submatrix_mul M N e e e e.bijective
  have hCT (M : MultiMat Y) :
      deleteUnitMatrix Y M.conjTranspose=(deleteUnitMatrix Y M).conjTranspose := rfl
  rw [eq,eq,hCT,deleteUnitTensor_formula]
  change ((c • U') * deleteUnitMatrix Y A) * (c • U').conjTranspose = _
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm (star c) c,hC,one_smul]
  exact congrArg (fun fi : Fintype (MultiIndex (Retain Y)) =>
    letI : Fintype (MultiIndex (Retain Y)) := fi
    U' * deleteUnitMatrix Y A * U'.conjTranspose) (Subsingleton.elim _ _)


def addUnitMatrixLocal (U : (i : Active Y)→Matrix (Y i.1) (Y i.1) ℂ)
    (i : P) : Matrix (Y i) (Y i) ℂ :=
  if h : 2≤Fintype.card (Y i) then U ⟨i,h⟩ else 1

theorem addUnitMatrixLocal_unitary (U : (i : Active Y)→Matrix (Y i.1) (Y i.1) ℂ)
    (hU : ∀ i,(U i).conjTranspose*U i=1) :
    ∀ i,(addUnitMatrixLocal Y U i).conjTranspose*(addUnitMatrixLocal Y U i)=1 := by
  intro i
  by_cases hi : 2≤Fintype.card (Y i)
  · simpa [addUnitMatrixLocal,hi] using hU ⟨i,hi⟩
  · simp [addUnitMatrixLocal,hi]

#print axioms deleteUnit_conjugation
end CDBipartite
