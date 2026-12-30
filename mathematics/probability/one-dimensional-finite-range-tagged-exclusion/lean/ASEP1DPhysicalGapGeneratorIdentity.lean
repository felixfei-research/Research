import ASEP1DPhysicalGapCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem physicalGapGenerator_eq (S:Finset ℤ) (p:ℤ→ℝ) (L R:ℤ) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (η:ℤ→Bool) (hη:labTwoSided η):
    orderGapGenerator S p L (Finset.Icc (-R) R) (F∘gapDecode) η=orderEnvGenerator S p R L F η:=by
  let V:=Finset.Icc (-R) R
  let K:=Finset.Icc (-(R+L)) (R+L)
  let A:=gapCylinderArrowOrigins V η L
  have hG:=physicalCylinder_as_gapCylinder R F hF
  unfold orderGapGenerator orderEnvGenerator
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  let f:=fun u=>F (orderArrowUpdate η u z)-F η
  have H:∀u,(F∘gapDecode) (gapSequence (orderArrowUpdate η u z))-(F∘gapDecode) (gapSequence η)=f u:=by
    intro u
    have hu:=orderArrowUpdate_twoSided η u z hη
    simp only [Function.comp_apply,gapDecode_encode _ hu.1 hu.2,gapDecode_encode _ hη.1 hη.2,f]
  simp_rw [H]
  change ∑u∈A,f u=∑u∈K,f u
  have H1:∑u∈A∩K,f u=∑u∈A,f u:=Finset.sum_subset Finset.inter_subset_left (by
    intro u hu hn
    have hm:u∉K:=fun h=>hn (Finset.mem_inter.mpr ⟨hu,h⟩)
    have hf:R+|z|< |u|:=by unfold K at hm;rw [Finset.mem_Icc,←abs_le,not_le] at hm;linarith [hZ z hz]
    unfold f
    rw [orderArrowUpdate_farPhysical R F hF hR η u z hf,sub_self])
  have H2:∑u∈A∩K,f u=∑u∈K,f u:=Finset.sum_subset Finset.inter_subset_right (by
    intro u hu hn
    have hm:u∉A:=fun h=>hn (Finset.mem_inter.mpr ⟨h,hu⟩)
    rw [←H,gapCylinderArrowOrigins_far V η hη L u z (hZ z hz) hm _ hG,sub_self])
  exact H1.symm.trans H2
#print axioms physicalGapGenerator_eq
end
end ASEP1D
