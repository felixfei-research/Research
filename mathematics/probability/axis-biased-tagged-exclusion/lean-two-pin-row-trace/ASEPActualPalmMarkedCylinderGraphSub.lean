import ASEPActualPalmMarkedAxisMixedArrowEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCylinderUnionSubSupport (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    ∀B,¬B⊆V∪W→g B-h B=0:=by
  intro B hB
  rw [hg B (fun h=>hB (h.trans Finset.subset_union_left)),hh B (fun h=>hB (h.trans Finset.subset_union_right)),sub_self]

theorem actualPalmCylinderUnionSubEval (ρ s:ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    actualCylinderEval ρ s (V∪W) (fun B=>g B-h B)=actualCylinderEval ρ s V g-actualCylinderEval ρ s W h:=by
  funext η
  rw [Pi.sub_apply,actualCylinderEvalEnlarge ρ s V _ Finset.subset_union_left g hg,
    actualCylinderEvalEnlarge ρ s W _ Finset.subset_union_right h hh,actualCylinderEvalSub]

theorem actualPalmCylinderUnionSubGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmCylinderSupport (V∪W)) (actualPalmCylinderGenerator ρ p (V∪W) (fun B=>g B-h B))=
      actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)-
      actualCylinderEval ρ s (actualPalmCylinderSupport W) (actualPalmCylinderGenerator ρ p W h):=by
  dsimp only
  let T:=fun i:Fin 4=>
    actualPalmBulkAffectedSites (V∪W) (actualPalmDirection (actualNearestTagKind i))∪
    (actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))∪actualPalmBulkAffectedSites W (actualPalmDirection (actualNearestTagKind i)))
  rw [←actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p T _ _ (actualPalmCylinderUnionSubSupport V W g h hg hh) (fun _=>Finset.subset_union_left),
      ←actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p T V g hg (fun _=>Finset.subset_union_left.trans Finset.subset_union_right),
      ←actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p T W h hh (fun _=>Finset.subset_union_right.trans Finset.subset_union_right),
      actualPalmCylinderUnionSubEval ρ _ V W g h hg hh,map_sub]

theorem actualPalmCylinderUnionSubLp (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    actualPalmCylinderLp (V∪W) (fun B=>g B-h B) (actualPalmCylinderUnionSubSupport V W g h hg hh)=
      actualPalmCylinderLp V g hg-actualPalmCylinderLp W h hh:=by
  apply lp.ext
  rw [lp.coeFn_sub]
  rfl

theorem actualPalmCylinderUnionSubGeneratorLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    actualPalmCylinderGeneratorLp ρ p (V∪W) (fun B=>g B-h B) (actualPalmCylinderUnionSubSupport V W g h hg hh)=
      actualPalmCylinderGeneratorLp ρ p V g hg-actualPalmCylinderGeneratorLp ρ p W h hh:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=actualPalmSupCylinderClosedVector ρ s (actualPalmCylinderSupport (V∪W)) (actualPalmCylinderGenerator ρ p (V∪W) (fun B=>g B-h B))
  let F:=actualPalmSupCylinderClosedVector ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let G:=actualPalmSupCylinderClosedVector ρ s (actualPalmCylinderSupport W) (actualPalmCylinderGenerator ρ p W h)
  have he:U=F-G:=by
    apply Subtype.ext;apply lp.ext
    rw [Submodule.coe_sub,lp.coeFn_sub]
    exact actualPalmCylinderUnionSubGeneratorEval ρ hρ hρ1 p V W g h hg hh
  have H:=congrArg (actualPalmSupClosureL2Map ρ hρ hρ1) he
  rw [map_sub] at H
  unfold U F G at H
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderGeneratorSupport ρ p _ _ (actualPalmCylinderUnionSubSupport V W g h hg hh)),
      actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderGeneratorSupport ρ p _ _ hg),
      actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderGeneratorSupport ρ p _ _ hh)] at H
  exact H

#print axioms actualPalmCylinderUnionSubSupport
#print axioms actualPalmCylinderUnionSubEval
#print axioms actualPalmCylinderUnionSubGeneratorEval
#print axioms actualPalmCylinderUnionSubLp
#print axioms actualPalmCylinderUnionSubGeneratorLp
end
end ASEPTwoPin
