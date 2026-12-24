import IwaniecActualPeriodicSharpNorm

/-! Concrete real exterior algebra coefficient Hilbert space, indexed
by increasing coordinate subsets. Left wedge by each coordinate vector
is the signed insertion operator. Its Hilbert adjoint is the signed
deletion (contraction), proved from the actual orthonormal basis. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

abbrev ActualExteriorSpace (d : Type*) [Fintype d] := EuclideanSpace ℝ (Finset d)

def actualWedgeSign (i : d) (S : Finset d) : ℝ :=
  (-1:ℝ)^((S.filter (fun j=>j < i)).card)

theorem actual_wedge_sign_square (i : d) (S : Finset d) :
    actualWedgeSign i S*actualWedgeSign i S=1 := by
  unfold actualWedgeSign
  rw [←mul_pow]
  norm_num

theorem actual_wedge_sign_insert (i j : d) (S : Finset d) (h : j∉S) :
    actualWedgeSign i (insert j S) = if j < i then -actualWedgeSign i S else actualWedgeSign i S := by
  unfold actualWedgeSign
  rw [Finset.filter_insert]
  split_ifs with hj
  · rw [Finset.card_insert_of_notMem (fun hm=>h (Finset.mem_filter.mp hm).1),pow_succ]
    ring
  · rfl

theorem actual_wedge_sign_erase_self (i : d) (S : Finset d) :
    actualWedgeSign i (S.erase i)=actualWedgeSign i S := by
  unfold actualWedgeSign
  congr 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨⟨_,hm⟩,hj⟩; exact ⟨hm,hj⟩
  · rintro ⟨hm,hj⟩; exact ⟨⟨hj.ne,hm⟩,hj⟩

def actualExteriorWedgeLinear (i : d) : ActualExteriorSpace d→ₗ[ℝ]ActualExteriorSpace d where
  toFun x := WithLp.toLp 2 (fun S=>if i∈S then actualWedgeSign i S*x (S.erase i) else 0)
  map_add' x y := by
    apply PiLp.ext
    intro S
    change (if i∈S then actualWedgeSign i S*(x (S.erase i)+y (S.erase i)) else 0)=
      (if i∈S then actualWedgeSign i S*x (S.erase i) else 0)+(if i∈S then actualWedgeSign i S*y (S.erase i) else 0)
    split_ifs <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro S
    change (if i∈S then actualWedgeSign i S*(c*x (S.erase i)) else 0)=c*(if i∈S then actualWedgeSign i S*x (S.erase i) else 0)
    split_ifs <;> ring

def actualExteriorWedge (i : d) : ActualExteriorSpace d→L[ℝ]ActualExteriorSpace d :=
  LinearMap.toContinuousLinearMap (actualExteriorWedgeLinear i)

theorem actual_wedge_coordinate (i : d) (x : ActualExteriorSpace d) (S : Finset d) :
    actualExteriorWedge i x S=if i∈S then actualWedgeSign i S*x (S.erase i) else 0 := rfl

theorem actual_wedge_basis (i : d) (S : Finset d) :
    actualExteriorWedge i ((EuclideanSpace.basisFun (Finset d) ℝ) S)=
      if i∈S then 0 else actualWedgeSign i S • (EuclideanSpace.basisFun (Finset d) ℝ) (insert i S) := by
  apply PiLp.ext
  intro T
  rw [actual_wedge_coordinate]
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

theorem actual_contraction_coordinate (i : d) (x : ActualExteriorSpace d) (S : Finset d) :
    (actualExteriorWedge i).adjoint x S=
      if i∈S then 0 else actualWedgeSign i S*x (insert i S) := by
  rw [←EuclideanSpace.basisFun_inner (Finset d) ℝ ((actualExteriorWedge i).adjoint x) S,ContinuousLinearMap.adjoint_inner_right,actual_wedge_basis]
  split_ifs with hi
  · rw [inner_zero_left]
  · rw [real_inner_smul_left,EuclideanSpace.basisFun_inner]

#print axioms IwaniecMartin.actual_wedge_sign_square
#print axioms IwaniecMartin.actual_wedge_sign_insert
#print axioms IwaniecMartin.actual_wedge_sign_erase_self
#print axioms IwaniecMartin.actual_wedge_coordinate
#print axioms IwaniecMartin.actual_wedge_basis
#print axioms IwaniecMartin.actual_contraction_coordinate
end IwaniecMartin
