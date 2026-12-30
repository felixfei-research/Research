import ASEP1DGapGeneratorEventual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def gapShift (k:ℤ) (g:ℤ→ℕ):ℤ→ℕ:=fun j=>g (k+j)
def gapShiftSupport (k:ℤ) (V:Finset ℤ):Finset ℤ:=V.image (fun j=>k+j)
theorem gapCylinder_shiftSupport (k:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F):
    gapCylinderSupport (gapShiftSupport k V) (F ∘ gapShift k):=by
  intro g h he
  apply hF
  intro j hj
  exact he (k+j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
theorem gapCylinderOrigins_shift (k:ℤ) (V:Finset ℤ) (η:ℤ→Bool) (hη:labTwoSided η) (L u:ℤ):
    u∈gapCylinderArrowOrigins (gapShiftSupport k V) η L↔
      u-orderPosition η k∈gapCylinderArrowOrigins V (orderReroot η k) L:=by
  unfold gapCylinderArrowOrigins gapShiftSupport
  constructor
  · intro hu
    obtain ⟨i,hi,hu⟩:=Finset.mem_biUnion.mp hu
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    refine Finset.mem_biUnion.mpr ⟨j,hj,?_⟩
    simp only [Finset.mem_union,Finset.mem_Icc,orderPosition_reroot η k j hη.1 hη.2,orderPosition_reroot η k (j+1) hη.1 hη.2,←add_assoc] at *
    omega
  · intro hu
    obtain ⟨j,hj,hu⟩:=Finset.mem_biUnion.mp hu
    refine Finset.mem_biUnion.mpr ⟨k+j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    simp only [Finset.mem_union,Finset.mem_Icc,orderPosition_reroot η k j hη.1 hη.2,orderPosition_reroot η k (j+1) hη.1 hη.2,←add_assoc] at *
    omega
theorem orderGapGenerator_shift (S:Finset ℤ) (p:ℤ→ℝ) (L k:ℤ) (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (η:ℤ→Bool) (hη:labTwoSided η):
    orderGapGenerator S p L (gapShiftSupport k V) (F ∘ gapShift k) η=orderGapGenerator S p L V F (orderReroot η k):=by
  unfold orderGapGenerator
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_bij (fun u _=>u-orderPosition η k)
  · intro u hu;exact (gapCylinderOrigins_shift k V η hη L u).mp hu
  · intro u hu v hv he;omega
  · intro u hu
    refine ⟨u+orderPosition η k,(gapCylinderOrigins_shift k V η hη L _).mpr (by simpa using hu),by omega⟩
  · intro u hu
    have H:=orderArrowUpdate_reroot η hη u z k
    have hU:=orderArrowUpdate_twoSided η u z hη
    have he:gapShift k (gapSequence η)=gapSequence (orderReroot η k):=funext fun j=>(gapSequence_reroot η k j hη.1 hη.2).symm
    have he2:gapShift k (gapSequence (orderArrowUpdate η u z))=gapSequence (orderReroot (orderArrowUpdate η u z) k):=funext fun j=>(gapSequence_reroot _ k j hU.1 hU.2).symm
    simp only [Function.comp_apply,he,he2,H]
#print axioms gapCylinder_shiftSupport
#print axioms gapCylinderOrigins_shift
#print axioms orderGapGenerator_shift
end
end ASEP1D
