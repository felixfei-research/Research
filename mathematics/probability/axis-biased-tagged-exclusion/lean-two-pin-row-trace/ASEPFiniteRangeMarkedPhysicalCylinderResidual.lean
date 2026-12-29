import ASEPFiniteRangeMarkedCylinderTimeEnergyBound
import ASEPActualPalmMarkedPhysicalCylinderResidual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeTaggedCylinderResidualSupport (D:Finset Site) (V:Finset Site):Finset Site:=
  V∪asepFiniteRangeCylinderSupport D V∪(D.image squeezeSite)

def asepFiniteRangeTaggedCylinderResidualCoeff (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(lam:ℂ)*g B-asepFiniteRangeCylinderGenerator ρ D p V g B-asepFiniteRangeDriftCloud ρ D p k B

theorem asepFiniteRangeTaggedCylinderResidualSupportExact (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):∀B,¬B⊆asepFiniteRangeTaggedCylinderResidualSupport D V→asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g B=0:=by
  intro B hB
  unfold asepFiniteRangeTaggedCylinderResidualSupport at hB
  unfold asepFiniteRangeTaggedCylinderResidualCoeff
  rw [hg B (fun h=>hB ((h.trans Finset.subset_union_left).trans Finset.subset_union_left)),
    asepFiniteRangeCylinderGeneratorSupport ρ D p V g hg B (fun h=>hB ((h.trans Finset.subset_union_right).trans Finset.subset_union_left)),
    asepFiniteRangeDriftCloudSupport ρ D p k B (fun h=>hB (h.trans Finset.subset_union_right))]
  ring

theorem asepFiniteRangeTaggedCylinderResidualEval (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (η:ActualPalmConfig):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g) η=
      (lam:ℂ)*actualCylinderEval ρ s V g η-
      actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) η-
      actualCylinderEval ρ s (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k) η:=by
  dsimp only
  let U:=asepFiniteRangeTaggedCylinderResidualSupport D V
  unfold asepFiniteRangeTaggedCylinderResidualCoeff
  change actualCylinderEval ρ _ U (fun B=> (fun C=>(lam:ℂ)*g C-asepFiniteRangeCylinderGenerator ρ D p V g C) B-asepFiniteRangeDriftCloud ρ D p k B) η=_
  rw [actualCylinderEvalSub,actualCylinderEvalSub,actualCylinderEvalScale]
  have hV:V⊆U:=Finset.subset_union_left.trans Finset.subset_union_left
  have hW:asepFiniteRangeCylinderSupport D V⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
  have hDr:(D.image squeezeSite)⊆U:=Finset.subset_union_right
  rw [←actualCylinderEvalEnlarge ρ _ V U hV g hg,←actualCylinderEvalEnlarge ρ _ _ U hW _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hg),
    ←actualCylinderEvalEnlarge ρ _ _ U hDr _ (asepFiniteRangeDriftCloudSupport ρ D p k)]

theorem asepFiniteRangeCylinderRealGeneratorEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) η).im=0:=by
  have H:=asepFiniteRangeCylinderRealCoeffGenerator D ρ hρ hρ1 p V g hg
  rw [actualPalmCylinderRealCoeffFixed ρ hρ hρ1 V g hg hReal] at H
  intro η
  have he:=congrArg (fun f=>actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) f η) H
  change _=actualCylinderEval ρ _ _ (actualPalmRealCoeffMap∘asepFiniteRangeCylinderGenerator ρ D p V g) η at he
  rw [actualPalmCylinderRealCoeffEval] at he
  have H':=congrArg Complex.im he
  exact H'.trans (by simp [actualPalmRealCoeffMap])

theorem asepFiniteRangeTaggedCylinderResidualRealEval (D:Finset Site) (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (k:Fin 2)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:ActualPalmConfig):
    (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g) η).im=0:=by
  rw [asepFiniteRangeTaggedCylinderResidualEval D lam ρ p k V g hg η,asepFiniteRangeDriftCloudPhysicalEval ρ hρ hρ1 D p k η]
  simp [Complex.sub_im,Complex.mul_im,hReal,asepFiniteRangeCylinderRealGeneratorEval D ρ hρ hρ1 p V g hg hReal]

theorem asepFiniteRangeTaggedCylinderResidualLp (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmCylinderLp (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g)
      (asepFiniteRangeTaggedCylinderResidualSupportExact D lam ρ p k V g hg)=
      (lam:ℂ) • actualPalmCylinderLp V g hg-asepFiniteRangeCylinderGeneratorLp ρ D p V g hg-asepFiniteRangeDriftCloud ρ D p k:=by
  apply lp.ext
  funext B
  simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change _=(lam:ℂ)*g B-asepFiniteRangeCylinderGenerator ρ D p V g B-asepFiniteRangeDriftCloud ρ D p k B
  rfl

#print axioms asepFiniteRangeTaggedCylinderResidualSupportExact
#print axioms asepFiniteRangeTaggedCylinderResidualEval
#print axioms asepFiniteRangeCylinderRealGeneratorEval
#print axioms asepFiniteRangeTaggedCylinderResidualRealEval
#print axioms asepFiniteRangeTaggedCylinderResidualLp
end
end ASEPTwoPin
