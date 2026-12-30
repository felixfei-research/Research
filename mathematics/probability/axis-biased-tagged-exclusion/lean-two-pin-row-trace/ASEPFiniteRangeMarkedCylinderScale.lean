import ASEPFiniteRangeMarkedCompletedJointCharacteristic
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepScaledCylinderSupport (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    ∀B,¬B⊆V→(c:ℂ)*g B=0:=fun B h=>by rw [hg B h,mul_zero]

theorem asepScaledCylinderLp (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    actualPalmCylinderLp V (fun B=>(c:ℂ)*g B) (asepScaledCylinderSupport V g hg c)=(c:ℂ)•actualPalmCylinderLp V g hg:=by
  apply lp.ext;funext B;rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul];rfl

theorem asepFiniteRangeCylinderScaleGeneratorEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (fun B=>(c:ℂ)*g B))=
    (c:ℂ)•actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g):=by
  dsimp only
  let S:=fun i=>actualPalmBulkAffectedSites V i
  rw [←asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V _ (asepScaledCylinderSupport V g hg c) (fun _ _=>Finset.Subset.rfl),
    ←asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V g hg (fun _ _=>Finset.Subset.rfl)]
  have he:actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V (fun B=>(c:ℂ)*g B)=(c:ℂ)•actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
    funext η;rw [Pi.smul_apply,smul_eq_mul,actualCylinderEvalScale]
  rw [he,map_smul]

theorem asepFiniteRangeCylinderScaleGeneratorLp (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    asepFiniteRangeCylinderGeneratorLp ρ D p V (fun B=>(c:ℂ)*g B) (asepScaledCylinderSupport V g hg c)=(c:ℂ)•asepFiniteRangeCylinderGeneratorLp ρ D p V g hg:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (fun B=>(c:ℂ)*g B))
  let F:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  have he:U=(c:ℂ)•F:=by
    apply Subtype.ext;apply lp.ext
    rw [Submodule.coe_smul,lp.coeFn_smul]
    exact asepFiniteRangeCylinderScaleGeneratorEval D ρ hρ hρ1 p V g hg c
  have H:=congrArg (actualPalmSupClosureL2Map ρ hρ hρ1) he
  rw [map_smul] at H
  unfold U F at H
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ (asepScaledCylinderSupport V g hg c)),
      actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ hg)] at H
  exact H

theorem asepFiniteRangeMarkedCylinderScaleGraph (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (c:ℝ):
    asepFiniteRangeMarkedCylinderGraphVector D ρ p V (fun B=>(c:ℂ)*g B) (asepScaledCylinderSupport V g hg c)=(c:ℂ)•asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg:=by
  apply Subtype.ext
  change (actualPalmCylinderLp V _ _,asepFiniteRangeCylinderGeneratorLp ρ D p V _ _)=(c:ℂ)•(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
  rw [asepScaledCylinderLp V g hg c,asepFiniteRangeCylinderScaleGeneratorLp D ρ hρ hρ1 p V g hg c]
  rfl

#print axioms asepScaledCylinderSupport
#print axioms asepScaledCylinderLp
#print axioms asepFiniteRangeCylinderScaleGeneratorEval
#print axioms asepFiniteRangeCylinderScaleGeneratorLp
#print axioms asepFiniteRangeMarkedCylinderScaleGraph
end
end ASEPTwoPin
