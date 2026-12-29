import ASEPActualPalmMarkedGraphMartingaleCompletion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def actualPalmRealCoeffMap (c:ℂ):ℂ:=((c.re:ℝ):ℂ)

theorem actualPalmCylinderRealCoeffSupport (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆V→actualPalmRealCoeffMap (g B)=0:=by intro B h;rw [hg B h];rfl

theorem actualPalmCylinderRealCoeffEval (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g) η=actualPalmRealCoeffMap (actualCylinderEval ρ s V g η):=by
  unfold actualCylinderEval actualPalmRealCoeffMap
  simp only [Function.comp_apply,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro B _
  have he:(∏i∈B,(actualBulkCentered ρ s (η i):ℂ))=((∏i∈B,actualBulkCentered ρ s (η i):ℝ):ℂ):=(Complex.ofReal_prod B (fun i=>actualBulkCentered ρ s (η i))).symm
  simp only [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_mul]

theorem actualPalmLocalGeneratorRealCoeff (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable) (η:ActualPalmConfig):
    actualPalmLocalGeneratorLinear p S (actualPalmRealCoeffMap∘F) η=
      actualPalmRealCoeffMap (actualPalmLocalGeneratorLinear p S F η):=by
  change actualPalmFiniteLocalGenerator p S (actualPalmRealCoeffMap∘F) η=actualPalmRealCoeffMap (actualPalmFiniteLocalGenerator p S F η)
  unfold actualPalmFiniteLocalGenerator actualPalmFiniteArrowSum actualPalmRealCoeffMap
  simp only [Function.comp_apply,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Complex.add_re]
  push_cast
  rfl

theorem actualPalmCylinderRealCoeffGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmCylinderGenerator ρ p V (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘actualPalmCylinderGenerator ρ p V g:=by
  let W:=actualPalmCylinderSupport V
  let s:=Real.sqrt (ρ*(1-ρ))
  let S:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  apply actualPalmCylinderCoeffUnique ρ hρ hρ1 W W _ _
    (actualPalmCylinderGeneratorSupport ρ p V _ (actualPalmCylinderRealCoeffSupport V g hg))
    (actualPalmCylinderRealCoeffSupport W _ (actualPalmCylinderGeneratorSupport ρ p V g hg))
  funext η
  change actualCylinderEval ρ s W (actualPalmCylinderGenerator ρ p V (actualPalmRealCoeffMap∘g)) η=actualCylinderEval ρ s W (actualPalmRealCoeffMap∘actualPalmCylinderGenerator ρ p V g) η
  rw [actualPalmCylinderRealCoeffEval]
  have he:actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g)=actualPalmRealCoeffMap∘actualCylinderEval ρ s V g:=funext (actualPalmCylinderRealCoeffEval ρ s V g)
  have h1:=congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V _ (actualPalmCylinderRealCoeffSupport V g hg) (fun _=>Finset.Subset.refl _)) η
  have h2:=congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g hg (fun _=>Finset.Subset.refl _)) η
  change actualPalmLocalGeneratorLinear p S (actualCylinderEval ρ s V (actualPalmRealCoeffMap∘g)) η=_ at h1
  rw [he,actualPalmLocalGeneratorRealCoeff,h2] at h1
  exact h1.symm

#print axioms actualPalmCylinderRealCoeffSupport
#print axioms actualPalmCylinderRealCoeffEval
#print axioms actualPalmLocalGeneratorRealCoeff
#print axioms actualPalmCylinderRealCoeffGenerator
end
end ASEPTwoPin
