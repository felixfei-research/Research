import LiebActualPhysicalPairSliceRadius

/-! The reflected pair parameter is the actual exchange of the j-th
coordinate of the first two particles, preserving full physical Lebesgue
measure and tube radius. Composing these coordinate exchanges gives the
ordinary particle transposition, allowing a telescoping fermionic estimate. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {n d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "Y" => (Fin n→E)
local notation "Z" => (Fin d→ℝ)
local notation "R" => (ℝ×(Z×(Z×Y)))
local notation "Q" => (ℝ×R)

def actualNegRealEquiv : ℝ≃ᵐ ℝ where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

def actualCoordinateReflection (j : Fin (d+1)) : X≃ᵐ X :=
  (actualPhysicalPairSlice j).symm.trans ((actualNegRealEquiv.prodCongr (MeasurableEquiv.refl R)).trans (actualPhysicalPairSlice j))

theorem actual_coordinate_reflection_chart (j : Fin (d+1)) (t : ℝ) (r : R) :
    actualCoordinateReflection j (actualPhysicalPairSlice j (t,r))=actualPhysicalPairSlice j (-t,r) := by
  simp only [actualCoordinateReflection, MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_apply]
  rfl

theorem actual_coordinate_reflection_measure (j : Fin (d+1)) :
    MeasurePreserving (actualCoordinateReflection j : X→X) volume volume := by
  unfold actualCoordinateReflection
  exact ((actual_physical_pair_slice_measure j).symm (actualPhysicalPairSlice j)).trans
    (((Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id (volume:Measure R))).trans
      (actual_physical_pair_slice_measure j))

set_option maxHeartbeats 1000000 in
theorem actual_coordinate_reflection_radius (j : Fin (d+1)) (x : X) :
    actualPhysicalConfigRadius (actualCoordinateReflection j x)=actualPhysicalConfigRadius x := by
  obtain ⟨⟨t,c,z0,z1,y⟩,rfl⟩ := (actualPhysicalPairSlice j).surjective x
  rw [actual_coordinate_reflection_chart]
  have h0 := actual_physical_radius_nonnegative (actualPhysicalPairSlice j (-t,c,z0,z1,y))
  have h1 := actual_physical_radius_nonnegative (actualPhysicalPairSlice j (t,c,z0,z1,y))
  have hs : (actualPhysicalConfigRadius (actualPhysicalPairSlice j (-t,c,z0,z1,y)))^2 =
      (actualPhysicalConfigRadius (actualPhysicalPairSlice j (t,c,z0,z1,y)))^2 := by
    rw [←actual_physical_radius_sq_eq,←actual_physical_radius_sq_eq,actual_pair_slice_radius_sq j (-t) c z0 z1 y,actual_pair_slice_radius_sq j t c z0 z1 y,neg_sq]
  exact le_antisymm ((sq_le_sq₀ h0 h1).mp hs.le) ((sq_le_sq₀ h1 h0).mp hs.ge)


set_option maxHeartbeats 1000000 in
theorem actual_coordinate_reflection_apply (j : Fin (d+1)) (x : X) (i : Fin (n+2)) (k : Fin (d+1)) :
    actualCoordinateReflection j x i k=if k=j then x (Equiv.swap (0:Fin (n+2)) 1 i) k else x i k := by
  obtain ⟨⟨t,c,z0,z1,y⟩,rfl⟩ := (actualPhysicalPairSlice j).surjective x
  rw [actual_coordinate_reflection_chart,actual_physical_pair_slice_apply,actual_physical_pair_slice_apply]
  by_cases hk : k=j
  · subst k
    rw [if_pos rfl]
    by_cases hi : i=0
    · subst i
      simp [Equiv.swap_apply_left,Fin.insertNth_apply_same]
      ring
    · by_cases hi1 : i=1
      · subst i
        simp [Equiv.swap_apply_right,Fin.insertNth_apply_same]
      · obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (show a≠0 from fun hh=>hi1 (by simpa [hh] using ha.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hi hi1,←ha,←hb]
        simp
  · rw [if_neg hk]
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hk
    rw [←hl]
    refine Fin.cases ?_ (fun a=>?_) i
    · simp
    · refine Fin.cases ?_ (fun b=>?_) a <;> simp

#print axioms actual_coordinate_reflection_chart
#print axioms actual_coordinate_reflection_measure
#print axioms actual_coordinate_reflection_radius
#print axioms actual_coordinate_reflection_apply
end LiebFiniteSpinSewing
