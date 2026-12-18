import EndoCircle
import Mathlib.Topology.Instances.AddCircle.Real
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem loop_range_Ico (f : ℝ→X) (hf : simpleLoop f) :
    f '' Ico 0 1 = f '' Icc 0 1 := by
  apply image_subset _ Ico_subset_Icc_self |>.antisymm
  rintro _ ⟨t,ht,rfl⟩
  by_cases H : t=1
  · subst t
    exact ⟨0,⟨le_rfl,zero_lt_one⟩,hf.2.2⟩
  · exact ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 H⟩,rfl⟩

theorem loop_reanchor {f : ℝ→X} (hf : simpleLoop f) {z : X} (hz : z∈f '' Icc 0 1) :
    ∃ g, simpleLoop g ∧ g '' Icc 0 1=f '' Icc 0 1 ∧ g 0=z := by
  obtain ⟨L,hLc,hLi,hLrange⟩ := simpleLoop_jordan_image f hf
  obtain ⟨p,hp⟩ := hLrange.symm ▸ hz
  let g : ℝ→X := fun t => L ((t:AddCircle (1:ℝ))+p)
  have hgC : Continuous g := hLc.comp ((AddCircle.continuous_mk' (1:ℝ)).add continuous_const)
  have hi : InjOn g (Ico 0 1) := by
    intro t ht s hs E
    have E' := add_right_cancel (hLi E)
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0:ℝ)) (by simpa using ht) (by simpa using hs)).mp E'
  have hEq : g 0=g 1 := by
    simp only [g,AddCircle.coe_zero,zero_add]
    rw [AddCircle.coe_period,zero_add]
  refine ⟨g,⟨hgC.continuousOn,hi,hEq⟩,?_,by simpa [g] using hp⟩
  rw [← hLrange]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨s,rfl⟩
    let t := AddCircle.equivIco (1:ℝ) 0 (s-p)
    have ht : t.val∈Ico (0:ℝ) 1 := by simpa using t.property
    have E : (t.val:AddCircle (1:ℝ))=s-p := (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply _
    exact ⟨t.val,Ico_subset_Icc_self ht,by simp [g,E]⟩

#print axioms loop_reanchor
end EndoJordan
