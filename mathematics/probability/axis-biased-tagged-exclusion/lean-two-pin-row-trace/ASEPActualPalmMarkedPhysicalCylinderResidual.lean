import ASEPActualPalmMarkedCylinderTimeEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmTaggedCylinderResidualSupport (V:Finset Site):Finset Site:=
  V∪actualPalmCylinderSupport V∪actualPalmTaggedDriftSupport

def actualPalmTaggedCylinderResidualCoeff (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(lam:ℂ)*g B-actualPalmCylinderGenerator ρ p V g B-actualPalmTaggedDriftCoeff ρ p k B

theorem actualPalmTaggedCylinderResidualSupportExact (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):∀B,¬B⊆actualPalmTaggedCylinderResidualSupport V→actualPalmTaggedCylinderResidualCoeff lam ρ p k V g B=0:=by
  intro B hB
  unfold actualPalmTaggedCylinderResidualSupport at hB
  unfold actualPalmTaggedCylinderResidualCoeff
  rw [hg B (fun h=>hB ((h.trans Finset.subset_union_left).trans Finset.subset_union_left)),
    actualPalmCylinderGeneratorSupport ρ p V g hg B (fun h=>hB ((h.trans Finset.subset_union_right).trans Finset.subset_union_left)),
    actualPalmTaggedDriftCoeffSupport ρ p k B (fun h=>hB (h.trans Finset.subset_union_right))]
  ring

theorem actualPalmTaggedCylinderResidualEval (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (η:ActualPalmConfig):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g) η=
      (lam:ℂ)*actualCylinderEval ρ s V g η-
      actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) η-
      actualCylinderEval ρ s actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k) η:=by
  dsimp only
  let U:=actualPalmTaggedCylinderResidualSupport V
  unfold actualPalmTaggedCylinderResidualCoeff
  change actualCylinderEval ρ _ U (fun B=> (fun C=>(lam:ℂ)*g C-actualPalmCylinderGenerator ρ p V g C) B-actualPalmTaggedDriftCoeff ρ p k B) η=_
  rw [actualCylinderEvalSub,actualCylinderEvalSub,actualCylinderEvalScale]
  have hV:V⊆U:=Finset.subset_union_left.trans Finset.subset_union_left
  have hW:actualPalmCylinderSupport V⊆U:=Finset.subset_union_right.trans Finset.subset_union_left
  have hD:actualPalmTaggedDriftSupport⊆U:=Finset.subset_union_right
  rw [←actualCylinderEvalEnlarge ρ _ V U hV g hg,←actualCylinderEvalEnlarge ρ _ _ U hW _ (actualPalmCylinderGeneratorSupport ρ p V g hg),
    ←actualCylinderEvalEnlarge ρ _ _ U hD _ (actualPalmTaggedDriftCoeffSupport ρ p k)]

theorem actualPalmCylinderRealCoeffFixed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    actualPalmRealCoeffMap∘g=g:=by
  apply actualPalmCylinderCoeffUnique ρ hρ hρ1 V V _ _ (actualPalmCylinderRealCoeffSupport V g hg) hg
  funext η
  change actualCylinderEval ρ _ V (actualPalmRealCoeffMap∘g) η=_
  rw [actualPalmCylinderRealCoeffEval]
  apply Complex.ext
  · rfl
  · simp [actualPalmRealCoeffMap,hReal]

theorem actualPalmCylinderRealGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) η).im=0:=by
  have H:=actualPalmCylinderRealCoeffGenerator ρ hρ hρ1 p V g hg
  rw [actualPalmCylinderRealCoeffFixed ρ hρ hρ1 V g hg hReal] at H
  intro η
  have he:=congrArg (fun f=>actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V) f η) H
  change _=actualCylinderEval ρ _ _ (actualPalmRealCoeffMap∘actualPalmCylinderGenerator ρ p V g) η at he
  rw [actualPalmCylinderRealCoeffEval] at he
  have H':=congrArg Complex.im he
  exact H'.trans (by simp [actualPalmRealCoeffMap])

theorem actualPalmTaggedCylinderResidualRealEval (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (k:Fin 2)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:ActualPalmConfig):
    (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g) η).im=0:=by
  rw [actualPalmTaggedCylinderResidualEval lam ρ p k V g hg η,actualPalmTaggedCenteredDriftEval ρ hρ hρ1 p k η]
  simp [Complex.sub_im,Complex.mul_im,hReal,actualPalmCylinderRealGeneratorEval ρ hρ hρ1 p V g hg hReal]

theorem actualPalmTaggedCylinderResidualLp (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmCylinderLp (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g)
      (actualPalmTaggedCylinderResidualSupportExact lam ρ p k V g hg)=
      (lam:ℂ) • actualPalmCylinderLp V g hg-actualPalmCylinderGeneratorLp ρ p V g hg-actualPalmTaggedDriftCloud ρ p k:=by
  apply lp.ext
  funext B
  simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change _=(lam:ℂ)*g B-actualPalmCylinderGenerator ρ p V g B-actualPalmTaggedDriftCloud ρ p k B
  rw [actualPalmTaggedDriftCloudExact]
  rfl

#print axioms actualPalmTaggedCylinderResidualSupportExact
#print axioms actualPalmTaggedCylinderResidualEval
#print axioms actualPalmCylinderRealCoeffFixed
#print axioms actualPalmCylinderRealGeneratorEval
#print axioms actualPalmTaggedCylinderResidualRealEval
#print axioms actualPalmTaggedCylinderResidualLp
end
end ASEPTwoPin
