import ASEPFiniteRangeTagTwoHopPermutation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCylinderPrefix (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (e:Equiv.Perm Site):
    actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (V.map e.toEmbedding) (actualCloudPermutation e g)

theorem asepFiniteRangeCylinderPrefixEval (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (e:Equiv.Perm Site) (η:Site→Bool):
    (asepFiniteRangeCylinderPrefix ρ V g e:ActualPalmBoundedObservable) η=
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (η∘e):=
  actualCylinderPermutationEval ρ _ V e g η

theorem asepFiniteRangeCylinderPrefixL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (e:Equiv.Perm Site):
    actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeCylinderPrefix ρ V g e)=actualCloudPermutationLp e (actualPalmCylinderLp V g hG):=by
  unfold asepFiniteRangeCylinderPrefix
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualCylinderPermutationSupport V e g hG)]
  apply lp.ext;rfl

def asepFiniteRangeCylinderPrefixDiff (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (e d:Equiv.Perm Site):
    actualPalmCylinderSupClosure:=
  asepFiniteRangeCylinderPrefix ρ V g (e*d)-asepFiniteRangeCylinderPrefix ρ V g e

theorem asepFiniteRangeCylinderPrefixDiffEval (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (e d:Equiv.Perm Site) (η:Site→Bool):
    (asepFiniteRangeCylinderPrefixDiff ρ V g e d:ActualPalmBoundedObservable) η=
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (η∘((e*d:Equiv.Perm Site):Site→Site))-
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (η∘e):=by
  change (asepFiniteRangeCylinderPrefix ρ V g (e*d):ActualPalmBoundedObservable) η-
    (asepFiniteRangeCylinderPrefix ρ V g e:ActualPalmBoundedObservable) η=_
  rw [asepFiniteRangeCylinderPrefixEval,asepFiniteRangeCylinderPrefixEval]

theorem asepFiniteRangeCylinderPrefixDiffL2Norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (e d:Equiv.Perm Site):
    ‖actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeCylinderPrefixDiff ρ V g e d)‖=
      ‖actualCloudPermutationLp d (actualPalmCylinderLp V g hG)-actualPalmCylinderLp V g hG‖:=by
  unfold asepFiniteRangeCylinderPrefixDiff
  rw [map_sub,asepFiniteRangeCylinderPrefixL2 ρ hρ hρ1 V g hG,asepFiniteRangeCylinderPrefixL2 ρ hρ hρ1 V g hG,
      ←actualCloudPermutationLpComp,←actualCloudPermutationLpSub,actualCloudPermutationLpNorm]

def asepFiniteRangeCylinderTagPrefix (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (z:Site) (e:Equiv.Perm Site):
    actualPalmCylinderSupClosure:=
  asepFiniteRangeCylinderPrefix ρ (asepFiniteRangeTagSupport V z) (asepFiniteRangeTagMark ρ z g) e

theorem asepFiniteRangeCylinderTagPrefixEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (z:Site) (e:Equiv.Perm Site) (η:Site→Bool):
    (asepFiniteRangeCylinderTagPrefix ρ V g z e:ActualPalmBoundedObservable) η=
      (1-(actualBulkOccupancy ((η∘e) (squeezeSite z)):ℂ))*
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (η∘((e*asepFiniteRangePalmEquiv z:Equiv.Perm Site):Site→Site))-
       actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (η∘e)):=by
  unfold asepFiniteRangeCylinderTagPrefix
  rw [asepFiniteRangeCylinderPrefixEval,asepFiniteRangeTagMarkCylinderEval ρ hρ hρ1 V z g hG]
  rfl

theorem asepFiniteRangeCylinderTagPrefixL2Norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (z:Site) (e:Equiv.Perm Site):
    ‖actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeCylinderTagPrefix ρ V g z e)‖=
      ‖actualPalmCylinderLp _ _ (asepFiniteRangeTagMarkSupport ρ V z g hG)‖:=by
  unfold asepFiniteRangeCylinderTagPrefix
  rw [asepFiniteRangeCylinderPrefixL2 ρ hρ hρ1 _ _ (asepFiniteRangeTagMarkSupport ρ V z g hG),actualCloudPermutationLpNorm]

#print axioms asepFiniteRangeCylinderPrefixL2
#print axioms asepFiniteRangeCylinderPrefixDiffL2Norm
#print axioms asepFiniteRangeCylinderTagPrefixEval
#print axioms asepFiniteRangeCylinderTagPrefixL2Norm
end
end ASEPTwoPin
