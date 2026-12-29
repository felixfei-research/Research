import ASEPFiniteRangeMarkedGraphMartingaleCompletion
import ASEPActualPalmMarkedRealPhysicalResolvent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeLocalGeneratorRealCoeff (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (η:ActualPalmConfig):
    asepFiniteRangeLocalGeneratorLinear D p S (actualPalmRealCoeffMap∘F) η=
      actualPalmRealCoeffMap (asepFiniteRangeLocalGeneratorLinear D p S F η):=by
  change asepFiniteRangeFiniteLocalGenerator D p S (actualPalmRealCoeffMap∘F) η=actualPalmRealCoeffMap (asepFiniteRangeFiniteLocalGenerator D p S F η)
  unfold asepFiniteRangeFiniteLocalGenerator asepFiniteRangeFiniteArrowSum actualPalmRealCoeffMap
  simp only [Function.comp_apply,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Complex.add_re]
  push_cast
  rfl

theorem asepFiniteRangeCylinderRealCoeffGenerator (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGenerator ρ D p V (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘asepFiniteRangeCylinderGenerator ρ D p V g:=by
  let W:=asepFiniteRangeCylinderSupport D V
  let s:=Real.sqrt (ρ*(1-ρ))
  let S:=fun i:Site=>actualPalmBulkAffectedSites V i
  apply actualPalmCylinderCoeffUnique ρ hρ hρ1 W W _ _
    (asepFiniteRangeCylinderGeneratorSupport ρ D p V _ (actualPalmCylinderRealCoeffSupport V g hg))
    (actualPalmCylinderRealCoeffSupport W _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hg))
  funext η
  change actualCylinderEval ρ s W (asepFiniteRangeCylinderGenerator ρ D p V (actualPalmRealCoeffMap∘g)) η=actualCylinderEval ρ s W (actualPalmRealCoeffMap∘asepFiniteRangeCylinderGenerator ρ D p V g) η
  rw [actualPalmCylinderRealCoeffEval]
  have he:actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘actualCylinderEval ρ s V g:=funext (actualPalmCylinderRealCoeffEval ρ s V g)
  have h1:=congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V _ (actualPalmCylinderRealCoeffSupport V g hg) (fun _ _=>Finset.Subset.refl _)) η
  have h2:=congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V g hg (fun _ _=>Finset.Subset.refl _)) η
  change asepFiniteRangeLocalGeneratorLinear D p S (actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g)) η=_ at h1
  rw [he,asepFiniteRangeLocalGeneratorRealCoeff,h2] at h1
  exact h1.symm

theorem asepFiniteRangeRealLpCylinderGenerator (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmRealLp (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)=
      asepFiniteRangeCylinderGeneratorLp ρ D p V (actualPalmRealCoeffMap∘g) (actualPalmCylinderRealCoeffSupport V g hg):=by
  apply lp.ext
  change actualPalmRealCoeffMap∘asepFiniteRangeCylinderGenerator ρ D p V g=asepFiniteRangeCylinderGenerator ρ D p V (actualPalmRealCoeffMap∘g)
  exact (asepFiniteRangeCylinderRealCoeffGenerator D ρ hρ hρ1 p V g hg).symm

#print axioms asepFiniteRangeLocalGeneratorRealCoeff
#print axioms asepFiniteRangeCylinderRealCoeffGenerator
#print axioms asepFiniteRangeRealLpCylinderGenerator
end
end ASEPTwoPin
