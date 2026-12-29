import ASEPFiniteRangeCycleProductTransport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeAbsoluteRelativeSites (K:Finset Site) (b:Site):Finset Site:=
  (K.erase b).image (fun x=>squeezeSite (x-b))

theorem asepFiniteRangeAbsoluteRelativeSitesMem (K:Finset Site) (b x:Site):
    x∈asepFiniteRangeAbsoluteRelativeSites K b↔b+unSqueezeSite x∈K:=by
  unfold asepFiniteRangeAbsoluteRelativeSites
  constructor
  · rintro h
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp h
    have hne:y-b≠0:=sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
    rw [←he,unSqueeze_squeeze _ hne,show b+(y-b)=y by abel]
    exact (Finset.mem_erase.mp hy).2
  · intro h
    refine Finset.mem_image.mpr ⟨b+unSqueezeSite x,Finset.mem_erase.mpr ⟨?_,h⟩,?_⟩
    · intro H
      exact asepUnSqueezeNonzero x (add_left_cancel (show b+unSqueezeSite x=b+0 by simpa using H))
    · rw [show b+unSqueezeSite x-b=unSqueezeSite x by abel,squeeze_unSqueeze]

def asepFiniteRangeAbsoluteRelativeMaskEquiv (K:Finset Site) (b:Site):
    {x:Site//x∈K.erase b}≃{y:Site//y∈asepFiniteRangeAbsoluteRelativeSites K b} where
  toFun x:=⟨squeezeSite (x.val-b),Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
  invFun y:=⟨b+unSqueezeSite y.val,Finset.mem_erase.mpr ⟨
      fun H=>asepUnSqueezeNonzero y.val (add_left_cancel (show b+unSqueezeSite y.val=b+0 by simpa using H)),
      (asepFiniteRangeAbsoluteRelativeSitesMem K b y.val).mp y.property⟩⟩
  left_inv x:=by
    apply Subtype.ext
    change b+unSqueezeSite (squeezeSite (x.val-b))=x.val
    rw [unSqueeze_squeeze _ (sub_ne_zero.mpr (Finset.mem_erase.mp x.property).1)]
    abel
  right_inv y:=by
    apply Subtype.ext
    change squeezeSite (b+unSqueezeSite y.val-b)=y.val
    rw [show b+unSqueezeSite y.val-b=unSqueezeSite y.val by abel,squeeze_unSqueeze]

theorem asepFiniteRangeAbsoluteRelativeMaskEquivApply (K:Finset Site) (b:Site) (x:{x:Site//x∈K.erase b}):
    (asepFiniteRangeAbsoluteRelativeMaskEquiv K b x).val=squeezeSite (x.val-b):=rfl

theorem asepFiniteRangeAbsoluteRelativeMaskEquivSymm (K:Finset Site) (b:Site)
    (x:{x:Site//x∈asepFiniteRangeAbsoluteRelativeSites K b}):
    ((asepFiniteRangeAbsoluteRelativeMaskEquiv K b).symm x).val=b+unSqueezeSite x.val:=rfl

#print axioms asepFiniteRangeAbsoluteRelativeSitesMem
#print axioms asepFiniteRangeAbsoluteRelativeMaskEquiv
end
end ASEPTwoPin
