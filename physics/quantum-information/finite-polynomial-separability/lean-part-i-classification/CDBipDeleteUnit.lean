import CDBipMultiNegative

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

abbrev Active := {i : P // 2 ≤ Fintype.card (Y i)}
abbrev Retain : Active Y→Type _ := fun i=>Y i.1
abbrev Deletable := {i : P // ¬2 ≤ Fintype.card (Y i)}

def localPoint (i : P) : Y i := Classical.choice inferInstance

theorem deleted_subsingleton (i : P) (hi : ¬2≤Fintype.card (Y i)) :
    Subsingleton (Y i) := Fintype.card_le_one_iff_subsingleton.mp (by omega)

def deleteUnitIndex : MultiIndex Y ≃ MultiIndex (Retain Y) where
  toFun x i := x i.1
  invFun x i := if h : 2≤Fintype.card (Y i) then x ⟨i,h⟩ else localPoint Y i
  left_inv x := by
    funext i
    dsimp
    split_ifs with hi
    · rfl
    · exact (deleted_subsingleton Y i hi).elim _ _
  right_inv x := by
    funext i
    simp [i.2]

@[simp] theorem deleteUnitIndex_apply (x : MultiIndex Y) (i : Active Y) :
    deleteUnitIndex Y x i=x i.val := rfl

@[simp] theorem deleteUnitIndex_symm_apply (x : MultiIndex (Retain Y)) (i : Active Y) :
    (deleteUnitIndex Y).symm x i.val=x i := by
  change (if h : 2≤Fintype.card (Y i.1) then x ⟨i.1,h⟩ else localPoint Y i.1)=x i
  rw [dif_pos i.2]

theorem tensor_delete_formula (u : (i : P)→Y i→ℂ) (x : MultiIndex Y) :
    tensorCoordinates24 u x =
      tensorCoordinates24 (fun i : Active Y=>u i.1) (deleteUnitIndex Y x) *
        ∏ i : Deletable Y, u i.1 (localPoint Y i.1) := by
  unfold tensorCoordinates24
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i=>2≤Fintype.card (Y i)) (fun i=>u i (x i))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [(deleted_subsingleton Y i.1 i.2).elim (x i.1) (localPoint Y i.1)]

theorem deleted_unit_phase (u : (i : P)→Y i→ℂ) (hu : ∀ i,normSum (u i)=1) :
    normSq (∏ i : Deletable Y, u i.1 (localPoint Y i.1))=1 := by
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  haveI : Subsingleton (Y i.1) := deleted_subsingleton Y i.1 i.2
  have H := hu i.1
  rw [normSum,Fintype.sum_subsingleton _ (localPoint Y i.1)] at H
  exact H

def deleteUnitMatrix (A : MultiMat Y) : MultiMat (Retain Y) :=
  A.submatrix (deleteUnitIndex Y).symm (deleteUnitIndex Y).symm

def addUnitMatrix (B : MultiMat (Retain Y)) : MultiMat Y :=
  B.submatrix (deleteUnitIndex Y) (deleteUnitIndex Y)

@[simp] theorem delete_add_unit (B : MultiMat (Retain Y)) :
    deleteUnitMatrix Y (addUnitMatrix Y B)=B := by
  ext i j; simp [deleteUnitMatrix,addUnitMatrix]

@[simp] theorem add_delete_unit (A : MultiMat Y) :
    addUnitMatrix Y (deleteUnitMatrix Y A)=A := by
  ext i j; simp [deleteUnitMatrix,addUnitMatrix]

theorem unitProduct_delete (u : (i : P)→Y i→ℂ) (hu : ∀ i,normSum (u i)=1) :
    deleteUnitMatrix Y (multiProductRankOne24 u) =
      multiProductRankOne24 (fun i : Active Y=>u i.1) := by
  let a := ∏ i : Deletable Y,u i.1 (localPoint Y i.1)
  have ha : a*star a=1 := (Complex.mul_conj a).trans
    (by rw [deleted_unit_phase Y u hu,Complex.ofReal_one])
  ext x y
  change tensorCoordinates24 u ((deleteUnitIndex Y).symm x) *
    star (tensorCoordinates24 u ((deleteUnitIndex Y).symm y))=_
  simp_rw [tensor_delete_formula Y u]
  simp only [Equiv.apply_symm_apply]
  change tensorCoordinates24 (fun i : Active Y=>u i.1) x * a *
    star (tensorCoordinates24 (fun i : Active Y=>u i.1) y*a)=_
  symm
  calc
    _ = (tensorCoordinates24 (fun i : Active Y=>u i.1) x *
       star (tensorCoordinates24 (fun i : Active Y=>u i.1) y))*1 := by
       change _ = _; rw [mul_one];rfl
    _ = _ := by rw [←ha,StarMul.star_mul]; ring

def addUnitLocal (v : (i : Active Y)→Y i.1→ℂ) (i : P) (x : Y i) : ℂ :=
  if h : 2≤Fintype.card (Y i) then v ⟨i,h⟩ x else 1

theorem addUnitLocal_norm (v : (i : Active Y)→Y i.1→ℂ)
    (hv : ∀ i,normSum (v i)=1) (i : P) : normSum (addUnitLocal Y v i)=1 := by
  by_cases hi : 2≤Fintype.card (Y i)
  · have hEq : addUnitLocal Y v i = v ⟨i,hi⟩ := by funext x; simp [addUnitLocal,hi]
    rw [hEq,hv]
  · haveI : Subsingleton (Y i) := deleted_subsingleton Y i hi
    simp [normSum,addUnitLocal,hi,Fintype.sum_subsingleton _ (localPoint Y i)]

def deleteUnitMap : MultiMat Y→ₗ[ℝ] MultiMat (Retain Y) where
  toFun := deleteUnitMatrix Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def addUnitMap : MultiMat (Retain Y)→ₗ[ℝ] MultiMat Y where
  toFun := addUnitMatrix Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem deleteUnit_normalized {A : MultiMat Y} (hA : A∈multiSep Y) :
    deleteUnitMatrix Y A∈multiSep (Retain Y) := by
  have hC : Convex ℝ {A : MultiMat Y | deleteUnitMap Y A∈multiSep (Retain Y)} :=
    (convex_convexHull ℝ _).linear_preimage (deleteUnitMap Y)
  apply (convexHull_min _ hC) hA
  rintro - ⟨u,hu,rfl⟩
  change deleteUnitMatrix Y _∈multiSep (Retain Y)
  rw [unitProduct_delete Y u hu]
  exact subset_convexHull ℝ _ ⟨fun i=>u i.1,fun i=>hu i.1,rfl⟩

theorem addUnit_normalized {B : MultiMat (Retain Y)} (hB : B∈multiSep (Retain Y)) :
    addUnitMatrix Y B∈multiSep Y := by
  have hC : Convex ℝ {B : MultiMat (Retain Y) | addUnitMap Y B∈multiSep Y} :=
    (convex_convexHull ℝ _).linear_preimage (addUnitMap Y)
  apply (convexHull_min _ hC) hB
  rintro - ⟨v,hv,rfl⟩
  change addUnitMatrix Y _∈multiSep Y
  let u := addUnitLocal Y v
  have hu := addUnitLocal_norm Y v hv
  have h := unitProduct_delete Y u hu
  have hv' : (fun i : Active Y=>u i.1)=v := by
    funext i x
    simp [u,addUnitLocal,i.2]
  rw [hv'] at h
  have hEq := congrArg (addUnitMatrix Y) h
  rw [add_delete_unit] at hEq
  rw [←hEq]
  exact subset_convexHull ℝ _ ⟨u,hu,rfl⟩

theorem deleteUnit_normalized_iff (A : MultiMat Y) :
    deleteUnitMatrix Y A∈multiSep (Retain Y) ↔ A∈multiSep Y :=
  ⟨fun h=>by simpa using addUnit_normalized Y h,deleteUnit_normalized Y⟩

theorem deleteUnit_cone_iff (A : MultiMat Y) :
    deleteUnitMatrix Y A∈coneOfMultiSep (Retain Y) ↔ A∈coneOfMultiSep Y := by
  constructor
  · rintro ⟨t,ht,B,hB,hEq⟩
    refine ⟨t,ht,addUnitMatrix Y B,addUnit_normalized Y hB,?_⟩
    have hh := congrArg (addUnitMap Y) hEq
    change addUnitMatrix Y (deleteUnitMatrix Y A)=addUnitMap Y (t • B) at hh
    rw [add_delete_unit,map_smul] at hh
    exact hh
  · rintro ⟨t,ht,B,hB,rfl⟩
    exact ⟨t,ht,deleteUnitMatrix Y B,deleteUnit_normalized Y hB,map_smul (deleteUnitMap Y) t B⟩

#print axioms deleteUnit_normalized_iff
#print axioms deleteUnit_cone_iff
end CDBipartite
