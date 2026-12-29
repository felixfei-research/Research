import ASEPActualPalmMarkedCylinderLocalBracketDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCylinderBracketSupport (V:Finset Site):Finset Site:=V∪actualPalmCylinderSupport V

def actualPalmMarkedCylinderBracketCoeff (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  let U:=actualPalmMarkedCylinderBracketSupport V
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) U
    (fun m=>((actualPalmMarkedCylinderBracketDensity ρ p V g (actualCylinderMaskExtend U m)):ℂ))

theorem actualPalmMarkedCylinderBracketCoeffSupport (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆actualPalmMarkedCylinderBracketSupport V→actualPalmMarkedCylinderBracketCoeff ρ p V g B=0:=
  actualCylinderCoefficientSupport _ _ _ _

theorem actualPalmMarkedCylinderBracketDensitySupportCongr (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η ξ:Site→Bool)
    (h:∀x∈actualPalmMarkedCylinderBracketSupport V,η x=ξ x):
    actualPalmMarkedCylinderBracketDensity ρ p V g η=actualPalmMarkedCylinderBracketDensity ρ p V g ξ:=by
  rw [actualPalmMarkedCylinderBracketDensityGenerator ρ hρ hρ1 p V g hg hR η,
    actualPalmMarkedCylinderBracketDensityGenerator ρ hρ hρ1 p V g hg hR ξ]
  have hV:∀x∈V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_left _ hx)
  have hU:∀x∈actualPalmCylinderSupport V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_right _ hx)
  rw [actualCylinderEvalSupportCongr _ _ V g η ξ hV,
    actualCylinderEvalSupportCongr _ _ (actualPalmCylinderSupport V) _ η ξ hU,
    actualCylinderEvalSupportCongr _ _ (actualPalmCylinderSupport V) _ η ξ hU]

theorem actualPalmMarkedCylinderBracketCoeffEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmMarkedCylinderBracketSupport V) (actualPalmMarkedCylinderBracketCoeff ρ p V g) η=
      (actualPalmMarkedCylinderBracketDensity ρ p V g η:ℂ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=actualPalmMarkedCylinderBracketSupport V
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold actualPalmMarkedCylinderBracketCoeff
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  congr 1
  apply actualPalmMarkedCylinderBracketDensitySupportCongr ρ hρ hρ1 p V g hg hR
  intro x hx
  simp [actualCylinderMaskExtend,hx]

#print axioms actualPalmMarkedCylinderBracketCoeffSupport
#print axioms actualPalmMarkedCylinderBracketDensitySupportCongr
#print axioms actualPalmMarkedCylinderBracketCoeffEval
end
end ASEPTwoPin
