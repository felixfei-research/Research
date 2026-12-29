import ASEPFiniteRangeAbsoluteRelativeFiniteMask
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteMaskLabels (K:Finset Site) (b:Site) (m:({x:Site//x∈K.erase b})→Bool) (x:Site):Fin 3:=
  if x=b then 2 else if h:x∈K.erase b then if m ⟨x,h⟩ then 1 else 0 else 0

theorem asepFiniteRangeAbsoluteMaskDecode (K:Finset Site) (b:Site) (m:({x:Site//x∈K.erase b})→Bool):
    asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m)=
      actualCylinderMaskExtend (asepFiniteRangeAbsoluteRelativeSites K b) (m∘(asepFiniteRangeAbsoluteRelativeMaskEquiv K b).symm):=by
  funext x
  have hx:b+unSqueezeSite x≠b:=by
    intro H;exact asepUnSqueezeNonzero x (add_left_cancel (show b+unSqueezeSite x=b+0 by simpa using H))
  unfold asepFiniteRangeAbsoluteTagDecode asepFiniteRangeAbsoluteMaskLabels actualCylinderMaskExtend
  rw [if_neg hx]
  by_cases h:x∈asepFiniteRangeAbsoluteRelativeSites K b
  · have H:b+unSqueezeSite x∈K.erase b:=Finset.mem_erase.mpr ⟨hx,(asepFiniteRangeAbsoluteRelativeSitesMem K b x).mp h⟩
    rw [dif_pos h,dif_pos H]
    have He:(asepFiniteRangeAbsoluteRelativeMaskEquiv K b).symm ⟨x,h⟩=⟨b+unSqueezeSite x,H⟩:=rfl
    rw [Function.comp_apply,He]
    cases hm:m ⟨b+unSqueezeSite x,H⟩ <;> simp [hm]
  · have H:b+unSqueezeSite x∉K.erase b:=fun H=>h ((asepFiniteRangeAbsoluteRelativeSitesMem K b x).mpr (Finset.mem_erase.mp H).2)
    simp [h,H]

theorem asepFiniteRangeAbsoluteMaskMean (K:Finset Site) (b:Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport (asepFiniteRangeAbsoluteRelativeSites K b) F)
    (M:ℝ) (hM:∀η,‖F η‖≤M):
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupLocalObservable _ F hF M hM)=
      ∑m:({x:Site//x∈K.erase b})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (asepFiniteRangeAbsoluteTagDecode b (asepFiniteRangeAbsoluteMaskLabels K b m)):=by
  rw [actualPalmSupLocalMeanWeight]
  simp_rw [asepFiniteRangeAbsoluteMaskDecode]
  symm
  convert asepFiniteRangeBernoulliTransportSum (asepFiniteRangeAbsoluteRelativeMaskEquiv K b) ρ (fun m=>F (actualCylinderMaskExtend _ m)) using 1 <;> congr 1 <;> ext x <;> simp

#print axioms asepFiniteRangeAbsoluteMaskDecode
#print axioms asepFiniteRangeAbsoluteMaskMean
end
end ASEPTwoPin
