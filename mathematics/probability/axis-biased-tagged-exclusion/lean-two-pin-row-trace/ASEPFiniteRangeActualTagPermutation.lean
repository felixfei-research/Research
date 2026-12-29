import ASEPFiniteRangeMatchedDriftDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepPhysicalPalmShiftNonzero (z p:Site) (hz:z≠0) (hp:p≠0):
    physicalPalmSiteShift z p≠0:=by
  rcases z with ⟨zx,zy⟩;rcases p with ⟨px,py⟩
  change (zx,zy)≠(0,0) at hz
  change (px,py)≠(0,0) at hp
  change physicalPalmSiteShift (zx,zy) (px,py)≠(0,0)
  unfold physicalPalmSiteShift
  simp only [Prod.mk.injEq] at *
  split_ifs with h
  · exact hz
  · intro H;apply h;simp only [Prod.mk.injEq] at H;constructor <;> omega

theorem asepPhysicalPalmShiftInverse (z p:Site) (hz:z≠0) (hp:p≠0):
    physicalPalmSiteShift (-z) (physicalPalmSiteShift z p)=p:=by
  rcases z with ⟨zx,zy⟩;rcases p with ⟨px,py⟩
  unfold physicalPalmSiteShift
  simp only [Prod.neg_mk,Prod.mk.injEq] at *
  split_ifs <;> simp_all <;> omega

theorem asepUnSqueezeNonzero (x:Site):unSqueezeSite x≠0:=by
  rcases x with ⟨a,b⟩
  unfold unSqueezeSite
  change _ ≠ ((0,0):Site)
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all <;> omega

theorem asepSqueezedPalmShiftInverse (z x:Site) (hz:z≠0):
    actualPalmSqueezedSiteShift (-z) (actualPalmSqueezedSiteShift z x)=x:=by
  unfold actualPalmSqueezedSiteShift
  rw [unSqueeze_squeeze _ (asepPhysicalPalmShiftNonzero z _ hz (asepUnSqueezeNonzero x)),
    asepPhysicalPalmShiftInverse z _ hz (asepUnSqueezeNonzero x),squeeze_unSqueeze]

def asepFiniteRangePalmTagEquiv (z:Site) (hz:z≠0):Site≃Site where
  toFun:=actualPalmSqueezedSiteShift z
  invFun:=actualPalmSqueezedSiteShift (-z)
  left_inv:=fun x=>asepSqueezedPalmShiftInverse z x hz
  right_inv:=fun x=>by simpa using asepSqueezedPalmShiftInverse (-z) x (neg_ne_zero.mpr hz)

theorem asepFiniteRangePalmTagLanding (z:Site) (hz:z≠0):
    asepFiniteRangePalmTagEquiv z hz (squeezeSite (-z))=squeezeSite z:=by
  change squeezeSite (physicalPalmSiteShift z (unSqueezeSite (squeezeSite (-z))))=_
  rw [unSqueeze_squeeze _ (neg_ne_zero.mpr hz)]
  rcases z with ⟨a,b⟩
  simp [physicalPalmSiteShift]

theorem asepFiniteRangePalmNearestTagEquiv (i:Fin 4):
    asepFiniteRangePalmTagEquiv (asepFiniteRangeDirection i) (by fin_cases i <;> decide)=actualPalmSiteEquiv (actualNearestTagKind i):=by
  apply Equiv.ext;intro x
  exact (actualPalmSiteEquiv_exact (actualNearestTagKind i) x).symm

#print axioms asepPhysicalPalmShiftNonzero
#print axioms asepPhysicalPalmShiftInverse
#print axioms asepUnSqueezeNonzero
#print axioms asepSqueezedPalmShiftInverse
#print axioms asepFiniteRangePalmTagEquiv
#print axioms asepFiniteRangePalmTagLanding
#print axioms asepFiniteRangePalmNearestTagEquiv
end
end ASEPTwoPin
