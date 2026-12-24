import IwaniecActualExteriorWedge

/-! The literal signed coordinate insertion and its Hilbert adjoint
satisfy both exterior nilpotence and canonical anticommutation.
These are checked on every coefficient, for all dimensions and all
exterior degrees at once. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [LinearOrder d]

theorem actual_wedge_sign_erase (i j : d) (S : Finset d) (h : j∈S) :
    actualWedgeSign i S=if j < i then -actualWedgeSign i (S.erase j) else actualWedgeSign i (S.erase j) := by
  have h' := actual_wedge_sign_insert i j (S.erase j) (Finset.notMem_erase j S)
  rwa [Finset.insert_erase h] at h'

theorem actual_wedge_anticommutation (i j : d) (x : ActualExteriorSpace d) :
    actualExteriorWedge i (actualExteriorWedge j x)+actualExteriorWedge j (actualExteriorWedge i x)=0 := by
  apply PiLp.ext
  intro S
  rw [PiLp.add_apply,PiLp.zero_apply]
  simp only [actual_wedge_coordinate]
  by_cases hij : i=j
  · subst j
    by_cases hi : i∈S
    · simp [hi,Finset.notMem_erase]
    · simp [hi]
  · by_cases hi : i∈S <;> by_cases hj : j∈S
    · have hi' : i∈S.erase j := Finset.mem_erase.mpr ⟨hij,hi⟩
      have hj' : j∈S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
      simp only [if_pos hi,if_pos hj,if_pos hi',if_pos hj']
      have he : x ((S.erase i).erase j)=x ((S.erase j).erase i) := congrArg (fun T=>x T) Finset.erase_right_comm
      rw [he]
      have hs1 := actual_wedge_sign_erase i j S hj
      have hs2 := actual_wedge_sign_erase j i S hi
      rcases lt_or_gt_of_ne hij with h|h
      · rw [if_neg (not_lt.mpr h.le)] at hs1
        rw [if_pos h] at hs2
        rw [hs1,hs2]
        ring
      · rw [if_pos h] at hs1
        rw [if_neg (not_lt.mpr h.le)] at hs2
        rw [hs1,hs2]
        ring
    · simp [hi,hj,Finset.mem_erase]
    · simp [hi,hj,Finset.mem_erase]
    · simp [hi,hj]

theorem actual_exterior_CAR (i j : d) (x : ActualExteriorSpace d) :
    (actualExteriorWedge i).adjoint (actualExteriorWedge j x)+
      actualExteriorWedge j ((actualExteriorWedge i).adjoint x)=if i=j then x else 0 := by
  apply PiLp.ext
  intro S
  rw [PiLp.add_apply]
  simp only [actual_wedge_coordinate,actual_contraction_coordinate]
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    by_cases hi : i∈S
    · simp only [if_pos hi,if_neg (Finset.notMem_erase i S),zero_add,actual_wedge_sign_erase_self,Finset.insert_erase hi]
      rw [←mul_assoc,actual_wedge_sign_square,one_mul]
      exact congrArg (fun T=>x T) (Finset.insert_erase hi)
    · have hi' : i∈insert i S := Finset.mem_insert_self i S
      simp only [if_neg hi,if_pos hi',add_zero,Finset.erase_insert hi]
      rw [actual_wedge_sign_insert i i S hi,if_neg (lt_irrefl i),←mul_assoc,actual_wedge_sign_square,one_mul]
      exact congrArg (fun T=>x T) (Finset.erase_insert hi)
  · rw [if_neg hij,PiLp.zero_apply]
    by_cases hi : i∈S <;> by_cases hj : j∈S
    · have h : i∈S.erase j := Finset.mem_erase.mpr ⟨hij,hi⟩
      simp [hi,hj,h]
    · simp [hi,hj]
    · have hI : j∈insert i S := Finset.mem_insert_of_mem hj
      have hE : i∉S.erase j := fun h=>hi (Finset.mem_erase.mp h).2
      simp only [if_neg hi,if_pos hj,if_pos hI,if_neg hE]
      have he : x ((insert i S).erase j)=x (insert i (S.erase j)) := congrArg (fun T=>x T) (Finset.erase_insert_of_ne hij)
      rw [he]
      have hs1 := actual_wedge_sign_insert j i S hi
      have hs2 := actual_wedge_sign_erase i j S hj
      rcases lt_or_gt_of_ne hij with h|h
      · rw [if_pos h] at hs1
        rw [if_neg (not_lt.mpr h.le)] at hs2
        rw [hs1,hs2]
        ring
      · rw [if_neg (not_lt.mpr h.le)] at hs1
        rw [if_pos h] at hs2
        rw [hs1,hs2]
        ring
    · have hJ : j∉insert i S := by simp [Ne.symm hij,hj]
      simp [hi,hj,hJ]

theorem literal_periodic_all_exterior_norm (n : ℕ)
    (φ ψ : ActualTorusC1Test (Fin (n+1)) (ActualExteriorSpace (Fin (n+1))))
    (p : ℝ) (hp : 2<p) :
    let X := actualExteriorContinuous actualExteriorWedge φ
    let Y := actualExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) ψ
    (∫ q,‖X q+Y q‖^p ∂(actualTorusHaar (Fin (n+1))))^(1/p) ≤
      (p-1)*(∫ q,‖X q-Y q‖^p ∂(actualTorusHaar (Fin (n+1))))^(1/p) :=
  literal_periodic_sharp_norm_from_actual_primitives actualExteriorWedge actual_exterior_CAR actual_wedge_anticommutation φ ψ p hp

#print axioms IwaniecMartin.actual_wedge_anticommutation
#print axioms IwaniecMartin.actual_exterior_CAR
#print axioms IwaniecMartin.literal_periodic_all_exterior_norm
end IwaniecMartin
