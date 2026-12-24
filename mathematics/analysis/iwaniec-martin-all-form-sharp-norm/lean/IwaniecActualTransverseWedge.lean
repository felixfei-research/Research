import IwaniecActualPlanarExteriorWitness

/-! The original constant transverse wedge W in the actual exterior
coefficient model. For two ordered distinguished coordinates below W,
the wedge is a concrete isometry and both contraction signs are
derived from the coefficient definition. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

def actualExteriorBasis (S : Finset d) : ActualExteriorSpace d :=
  EuclideanSpace.basisFun (Finset d) ℝ S

theorem actual_contraction_basis (i : d) (S : Finset d) :
    (actualExteriorWedge i).adjoint (actualExteriorBasis S)=
      if i∈S then actualWedgeSign i S • actualExteriorBasis (S.erase i) else 0 := by
  apply PiLp.ext
  intro T
  rw [actual_contraction_coordinate]
  by_cases hi : i∈S
  · rw [if_pos hi,PiLp.smul_apply,smul_eq_mul]
    by_cases ht : i∈T
    · rw [if_pos ht]
      have hne : T≠S.erase i := fun h=>(Finset.notMem_erase i S) (h ▸ ht)
      simp [actualExteriorBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,hne]
    · rw [if_neg ht]
      by_cases hT : T=S.erase i
      · subst T
        rw [Finset.insert_erase hi,actual_wedge_sign_erase_self]
        simp [actualExteriorBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
      · have hne : insert i T≠S := by
          intro h
          exact hT (by rw [←h,Finset.erase_insert ht])
        simp [actualExteriorBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,hT,hne]
  · rw [if_neg hi,PiLp.zero_apply]
    by_cases ht : i∈T
    · rw [if_pos ht]
    · rw [if_neg ht]
      have hne : insert i T≠S := fun h=>hi (h ▸ Finset.mem_insert_self i T)
      simp [actualExteriorBasis,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,hne]

theorem actual_transverse_sign_one (i : d) (W : Finset d) (hW : ∀ w∈W,i<w) :
    actualWedgeSign i W=1 := by
  unfold actualWedgeSign
  have he : W.filter (fun w : d => w < i)=∅ := Finset.filter_eq_empty_iff.mpr fun w hw=>not_lt_of_ge (hW w hw).le
  rw [he,Finset.card_empty,pow_zero]

theorem actual_transverse_wedge_contr (i j : d) (W : Finset d)
    (hij : i<j) (hW : ∀ w∈W,j<w) :
    actualExteriorWedge i (actualExteriorBasis W)=actualExteriorBasis (insert i W) ∧
    actualExteriorWedge j (actualExteriorBasis W)=actualExteriorBasis (insert j W) ∧
    (actualExteriorWedge i).adjoint (actualExteriorBasis (insert i (insert j W)))=actualExteriorBasis (insert j W) ∧
    (actualExteriorWedge j).adjoint (actualExteriorBasis (insert i (insert j W)))= -actualExteriorBasis (insert i W) := by
  have hi : i∉W := fun h=>lt_irrefl i (hij.trans (hW i h))
  have hj : j∉W := fun h=>lt_irrefl j (hW j h)
  have hi' : i∉insert j W := by simp [hij.ne,hi]
  have hj' : j∉insert i W := by simp [hij.ne.symm,hj]
  have hsi := actual_transverse_sign_one i W fun w hw=>hij.trans (hW w hw)
  have hsj := actual_transverse_sign_one j W hW
  have hsi' : actualWedgeSign i (insert j W)=1 := actual_transverse_sign_one i _ (by
    intro w hw
    rcases Finset.mem_insert.mp hw with h|h
    · simpa [h] using hij
    · exact hij.trans (hW w h))
  have hsj' : actualWedgeSign j (insert i W)= -1 := by
    rw [actual_wedge_sign_insert j i W hi,if_pos hij,hsj]
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualExteriorBasis
    rw [actual_wedge_basis,if_neg hi,hsi,one_smul]
  · unfold actualExteriorBasis
    rw [actual_wedge_basis,if_neg hj,hsj,one_smul]
  · rw [actual_contraction_basis,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert hi',
      ←actual_wedge_sign_erase_self,Finset.erase_insert hi',hsi',one_smul]
  · rw [Finset.insert_comm i j,actual_contraction_basis,if_pos (Finset.mem_insert_self _ _),
      Finset.erase_insert hj',←actual_wedge_sign_erase_self,Finset.erase_insert hj',hsj',neg_one_smul]

def actualTransverseEmbed (i j : d) (W : Finset d) (z : ℝ×ℝ) : ActualExteriorSpace d :=
  z.1 • actualExteriorBasis (insert i W)+z.2 • actualExteriorBasis (insert j W)

theorem actual_transverse_embed_norm (i j : d) (W : Finset d) (hij : i<j)
    (hW : ∀ w∈W,j<w) (z : ℝ×ℝ) :
    ‖actualTransverseEmbed i j W z‖=actualPlanarRadius z := by
  have hi : i∉W := fun h=>lt_irrefl i (hij.trans (hW i h))
  have hn : insert i W≠insert j W := by
    intro h
    have hh : i∈insert j W := h ▸ Finset.mem_insert_self i W
    exact (Finset.mem_insert.mp hh).elim hij.ne hi
  let A := insert i W
  let B := insert j W
  have hO := (EuclideanSpace.basisFun (Finset d) ℝ).orthonormal
  have hI := orthonormal_iff_ite.mp hO
  have h0 : inner ℝ (actualExteriorBasis A) (actualExteriorBasis A)=1 := by
    unfold actualExteriorBasis; rw [hI,if_pos rfl]
  have h1 : inner ℝ (actualExteriorBasis B) (actualExteriorBasis B)=1 := by
    unfold actualExteriorBasis; rw [hI,if_pos rfl]
  have h01 : inner ℝ (actualExteriorBasis A) (actualExteriorBasis B)=0 := by
    unfold actualExteriorBasis; rw [hI,if_neg hn]
  have h10 : inner ℝ (actualExteriorBasis B) (actualExteriorBasis A)=0 := by
    unfold actualExteriorBasis; rw [hI,if_neg hn.symm]
  have h : ‖actualTransverseEmbed i j W z‖^2=z.1^2+z.2^2 := by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (z.1 • actualExteriorBasis A+z.2 • actualExteriorBasis B)
      (z.1 • actualExteriorBasis A+z.2 • actualExteriorBasis B)=_
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h0,h1,h01,h10]
    ring
  unfold actualPlanarRadius
  rw [←h,Real.sqrt_sq (norm_nonneg _)]

#print axioms IwaniecMartin.actual_contraction_basis
#print axioms IwaniecMartin.actual_transverse_sign_one
#print axioms IwaniecMartin.actual_transverse_wedge_contr
#print axioms IwaniecMartin.actual_transverse_embed_norm
end IwaniecMartin
