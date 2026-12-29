import ASEPFiniteRangeMarkedRawAxisArrowCovariance
import ASEPActualPalmMarkedCylinderGraphSub
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeCylinderUnionSubGeneratorEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D (V∪W)) (asepFiniteRangeCylinderGenerator ρ D p (V∪W) (fun B=>g B-h B))=
      actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)-
      actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D W) (asepFiniteRangeCylinderGenerator ρ D p W h):=by
  dsimp only
  let T:=fun i:Site=>
    actualPalmBulkAffectedSites (V∪W) i∪
    (actualPalmBulkAffectedSites V i∪actualPalmBulkAffectedSites W i)
  rw [←asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p T _ _ (actualPalmCylinderUnionSubSupport V W g h hg hh) (fun _ _=>Finset.subset_union_left),
      ←asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p T V g hg (fun _ _=>Finset.subset_union_left.trans Finset.subset_union_right),
      ←asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p T W h hh (fun _ _=>Finset.subset_union_right.trans Finset.subset_union_right),
      actualPalmCylinderUnionSubEval ρ _ V W g h hg hh,map_sub]

theorem asepFiniteRangeCylinderUnionSubGeneratorLp (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    asepFiniteRangeCylinderGeneratorLp ρ D p (V∪W) (fun B=>g B-h B) (actualPalmCylinderUnionSubSupport V W g h hg hh)=
      asepFiniteRangeCylinderGeneratorLp ρ D p V g hg-asepFiniteRangeCylinderGeneratorLp ρ D p W h hh:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D (V∪W)) (asepFiniteRangeCylinderGenerator ρ D p (V∪W) (fun B=>g B-h B))
  let F:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let G:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D W) (asepFiniteRangeCylinderGenerator ρ D p W h)
  have he:U=F-G:=by
    apply Subtype.ext;apply lp.ext
    rw [Submodule.coe_sub,lp.coeFn_sub]
    exact asepFiniteRangeCylinderUnionSubGeneratorEval D ρ hρ hρ1 p V W g h hg hh
  have H:=congrArg (actualPalmSupClosureL2Map ρ hρ hρ1) he
  rw [map_sub] at H
  unfold U F G at H
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ (actualPalmCylinderUnionSubSupport V W g h hg hh)),
      actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ hg),
      actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ hh)] at H
  exact H

#print axioms asepFiniteRangeCylinderUnionSubGeneratorEval
#print axioms asepFiniteRangeCylinderUnionSubGeneratorLp
end
end ASEPTwoPin
