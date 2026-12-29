import ASEPFiniteRangeCycleAllPlacementSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeRelativeMaskExpectation (W:Finset Site) (ρ:ℝ) (F:ActualPalmObservable):ℂ:=
  ∑m:({x:Site//x∈W})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (actualCylinderMaskExtend W m)

theorem asepFiniteRangeLocalObservableBound (W:Finset Site) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport W F):
    ∃M:ℝ,∀η,‖F η‖≤M:=by
  refine ⟨∑m:({x:Site//x∈W})→Bool,‖F (actualCylinderMaskExtend W m)‖,fun η=>?_⟩
  let m:({x:Site//x∈W})→Bool:=fun x=>η x.val
  have H:F η=F (actualCylinderMaskExtend W m):=hF _ _ (fun x hx=>by simp [actualCylinderMaskExtend,hx,m])
  rw [H]
  exact Finset.single_le_sum (f:=fun m=>‖F (actualCylinderMaskExtend W m)‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ m)

theorem asepFiniteRangeAbsoluteRelativeExpectationEq (K W:Finset Site) (b:Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (hW:W⊆asepFiniteRangeAbsoluteRelativeSites K b) (F:ActualPalmObservable) (hF:actualPalmObservableSupport W F):
    asepFiniteRangeAbsoluteMaskExpectation K b ρ F=asepFiniteRangeRelativeMaskExpectation W ρ F:=by
  obtain ⟨M,hM⟩:=asepFiniteRangeLocalObservableBound W F hF
  have hF':actualPalmObservableSupport (asepFiniteRangeAbsoluteRelativeSites K b) F:=
    fun η ξ h=>hF η ξ (fun x hx=>h x (hW hx))
  have He:actualPalmSupLocalObservable W F hF M hM=actualPalmSupLocalObservable _ F hF' M hM:=by
    apply Subtype.ext
    apply lp.ext
    rfl
  unfold asepFiniteRangeAbsoluteMaskExpectation asepFiniteRangeRelativeMaskExpectation
  rw [←asepFiniteRangeAbsoluteMaskMean K b ρ hρ hρ1 F hF' M hM,
    ←actualPalmSupLocalMeanWeight ρ hρ hρ1 W F hF M hM,He]

def asepFiniteRangeCycleAbsoluteSupport {ι:Type*} [Fintype ι] (v:ι↪Site) (B W:Finset Site):Finset Site:=
  (Finset.univ.image v)∪(B.biUnion fun b=>W.image (fun x=>b+unSqueezeSite x))

theorem asepFiniteRangeCycleAbsoluteSupportContains {ι:Type*} [Fintype ι]
    (v:ι↪Site) (B W:Finset Site) (i:ι):v i∈asepFiniteRangeCycleAbsoluteSupport v B W:=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem asepFiniteRangeCycleAbsoluteSupportRelative {ι:Type*} [Fintype ι]
    (v:ι↪Site) (B W:Finset Site) (b:Site) (hb:b∈B):
    W⊆asepFiniteRangeAbsoluteRelativeSites (asepFiniteRangeCycleAbsoluteSupport v B W) b:=by
  intro x hx
  apply (asepFiniteRangeAbsoluteRelativeSitesMem _ _ _).mpr
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩)

#print axioms asepFiniteRangeLocalObservableBound
#print axioms asepFiniteRangeAbsoluteRelativeExpectationEq
#print axioms asepFiniteRangeCycleAbsoluteSupportRelative
end
end ASEPTwoPin
