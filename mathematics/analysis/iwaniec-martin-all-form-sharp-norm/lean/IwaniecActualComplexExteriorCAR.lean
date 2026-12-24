import IwaniecActualGenericCARCompactNorm
/-! The literal complex exterior coordinate matrices have the same
real insertion and deletion signs as the real exterior algebra. Their
complex Hilbert adjoints and componentwise action are checked. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open Complex
open scoped RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

def actualComplexExteriorWedgeLinear (i : d) : V→ₗ[ℂ]V where
  toFun x := WithLp.toLp 2 (fun S=>if i∈S then (actualWedgeSign i S:ℂ)*x (S.erase i) else 0)
  map_add' x y := by
    apply PiLp.ext
    intro S
    change (if i∈S then (actualWedgeSign i S:ℂ)*(x (S.erase i)+y (S.erase i)) else 0)=
      (if i∈S then (actualWedgeSign i S:ℂ)*x (S.erase i) else 0)+(if i∈S then (actualWedgeSign i S:ℂ)*y (S.erase i) else 0)
    split_ifs <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro S
    change (if i∈S then (actualWedgeSign i S:ℂ)*(a*x (S.erase i)) else 0)=a*(if i∈S then (actualWedgeSign i S:ℂ)*x (S.erase i) else 0)
    split_ifs <;> ring

def actualComplexExteriorWedge (i : d) : V→L[ℂ]V :=
  LinearMap.toContinuousLinearMap (actualComplexExteriorWedgeLinear i)

theorem actual_complex_wedge_coordinate (i : d) (x : V) (S : Finset d) :
    actualComplexExteriorWedge i x S=if i∈S then (actualWedgeSign i S:ℂ)*x (S.erase i) else 0 := rfl

theorem actual_complex_wedge_basis (i : d) (S : Finset d) :
    actualComplexExteriorWedge i ((EuclideanSpace.basisFun (Finset d) ℂ) S)=
      if i∈S then 0 else (actualWedgeSign i S:ℂ) • (EuclideanSpace.basisFun (Finset d) ℂ) (insert i S) := by
  apply PiLp.ext
  intro T
  rw [actual_complex_wedge_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi,PiLp.zero_apply]
    by_cases ht : i∈T
    · rw [if_pos ht,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
      have hne : T.erase i≠S := by
        intro he
        exact (Finset.notMem_erase i T) (he.symm ▸ hi)
      simp [hne]
    · rw [if_neg ht]
  · rw [if_neg hi,PiLp.smul_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply,EuclideanSpace.single_apply,smul_eq_mul]
    by_cases ht : i∈T
    · rw [if_pos ht]
      by_cases hEq : T.erase i=S
      · have hT : T=insert i S := by rw [←hEq,Finset.insert_erase ht]
        rw [if_pos hEq,if_pos hT,mul_one,mul_one,←hEq,actual_wedge_sign_erase_self]
      · have hT : T≠insert i S := by
          intro he
          exact hEq (by rw [he,Finset.erase_insert hi])
        simp [hEq,hT]
    · rw [if_neg ht]
      have hT : T≠insert i S := by
        intro h
        exact ht (h.symm ▸ Finset.mem_insert_self i S)
      simp [hT]

theorem actual_complex_contraction_coordinate (i : d) (x : V) (S : Finset d) :
    (actualComplexExteriorWedge i).adjoint x S=
      if i∈S then 0 else (actualWedgeSign i S:ℂ)*x (insert i S) := by
  rw [←EuclideanSpace.basisFun_inner (Finset d) ℂ ((actualComplexExteriorWedge i).adjoint x) S,
    ContinuousLinearMap.adjoint_inner_right,actual_complex_wedge_basis]
  split_ifs with hi
  · rw [inner_zero_left]
  · rw [inner_smul_left,EuclideanSpace.basisFun_inner]
    simp

theorem actual_complex_wedge_pair (i : d) (a b : U) :
    actualComplexExteriorWedge i (actualComplexExteriorPair a b)=
      actualComplexExteriorPair (actualExteriorWedge i a) (actualExteriorWedge i b) := by
  apply PiLp.ext
  intro S
  rw [actual_complex_wedge_coordinate]
  change (if i∈S then (actualWedgeSign i S:ℂ)*((a (S.erase i):ℂ)+Complex.I*(b (S.erase i):ℂ)) else 0)=
    ((actualExteriorWedge i a S:ℝ):ℂ)+Complex.I*((actualExteriorWedge i b S:ℝ):ℂ)
  rw [actual_wedge_coordinate,actual_wedge_coordinate]
  split_ifs <;> push_cast <;> ring

theorem actual_complex_contraction_pair (i : d) (a b : U) :
    (actualComplexExteriorWedge i).adjoint (actualComplexExteriorPair a b)=
      actualComplexExteriorPair ((actualExteriorWedge i).adjoint a) ((actualExteriorWedge i).adjoint b) := by
  apply PiLp.ext
  intro S
  rw [actual_complex_contraction_coordinate]
  change (if i∈S then 0 else (actualWedgeSign i S:ℂ)*((a (insert i S):ℂ)+Complex.I*(b (insert i S):ℂ)))=
    (((actualExteriorWedge i).adjoint a S:ℝ):ℂ)+Complex.I*(((actualExteriorWedge i).adjoint b S:ℝ):ℂ)
  rw [actual_contraction_coordinate,actual_contraction_coordinate]
  split_ifs <;> push_cast <;> ring

theorem actual_complex_exterior_pair_add (a b c e : U) :
    actualComplexExteriorPair a b+actualComplexExteriorPair c e=actualComplexExteriorPair (a+c) (b+e) := by
  apply PiLp.ext
  intro S
  change ((a S:ℂ)+Complex.I*(b S:ℂ))+((c S:ℂ)+Complex.I*(e S:ℂ))=
    ((a S+c S:ℝ):ℂ)+Complex.I*((b S+e S:ℝ):ℂ)
  push_cast
  ring

theorem actual_complex_exterior_pair_zero :
    actualComplexExteriorPair (0:U) 0=0 := by
  apply PiLp.ext
  intro S
  change ((0:U) S:ℂ)+Complex.I*((0:U) S:ℂ)=(0:V) S
  simp

theorem actual_complex_exterior_CAR (i j : d) (z : V) :
    (actualComplexExteriorWedge i).adjoint (actualComplexExteriorWedge j z)+
      actualComplexExteriorWedge j ((actualComplexExteriorWedge i).adjoint z)=if i=j then z else 0 := by
  rw [←actual_complex_exterior_pair_reconstruct z,actual_complex_wedge_pair,actual_complex_contraction_pair,
    actual_complex_contraction_pair,actual_complex_wedge_pair,actual_complex_exterior_pair_add,
    actual_exterior_CAR,actual_exterior_CAR]
  split_ifs <;> simp [actual_complex_exterior_pair_zero]

theorem actual_complex_wedge_anticommutation (i j : d) (z : V) :
    actualComplexExteriorWedge i (actualComplexExteriorWedge j z)+
      actualComplexExteriorWedge j (actualComplexExteriorWedge i z)=0 := by
  rw [←actual_complex_exterior_pair_reconstruct z,actual_complex_wedge_pair,actual_complex_wedge_pair,
    actual_complex_wedge_pair,actual_complex_wedge_pair,actual_complex_exterior_pair_add,
    actual_wedge_anticommutation,actual_wedge_anticommutation,actual_complex_exterior_pair_zero]

#print axioms IwaniecMartin.actual_complex_wedge_coordinate
#print axioms IwaniecMartin.actual_complex_contraction_coordinate
#print axioms IwaniecMartin.actual_complex_wedge_pair
#print axioms IwaniecMartin.actual_complex_contraction_pair
#print axioms IwaniecMartin.actual_complex_exterior_CAR
#print axioms IwaniecMartin.actual_complex_wedge_anticommutation
end IwaniecMartin
