import ASEPActualPalmMarkedWeightedCorrectedCylinderDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedWeightedCorrectedBracketSupport (V:Finset Site):Finset Site:=
  actualPalmMarkedCylinderBracketSupport V∪(Finset.univ.biUnion (fun i:Fin 4=>actualPalmMarkedMixedBracketSupport i V))∪
    Finset.univ.image (fun i:Fin 4=>squeezeSite (actualPalmDirection (actualNearestTagKind i)))

theorem actualPalmMarkedWeightedCorrectedDensitySupportCongr (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η ξ:Site→Bool)
    (h:∀x∈actualPalmMarkedWeightedCorrectedBracketSupport V,η x=ξ x):
    actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η=actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g ξ:=by
  rw [actualPalmMarkedWeightedCorrectedCylinderDensityExpansion ρ p k V g hR,actualPalmMarkedWeightedCorrectedCylinderDensityExpansion ρ p k V g hR]
  have hr (i:Fin 4):actualPalmTagRateEnv p i η=actualPalmTagRateEnv p i ξ:=by
    have H:=h (squeezeSite (actualPalmDirection (actualNearestTagKind i))) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    unfold actualPalmTagRateEnv actualPalmMarkedRate actualPalmArrowGate actualPalmTagGate
    dsimp only
    rw [H]
  have hm (i:Fin 4):actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η=
      actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i ξ:=by
    have H:∀x∈actualPalmMarkedMixedBracketSupport i V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))
    have h1:=actualCylinderEvalSupportCongr ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmMarkedMixedBracketSupport i V) (actualPalmMarkedMixedBracketCoeff ρ p i g) η ξ H
    rw [actualPalmMarkedMixedBracketCoeffEval ρ hρ hρ1 p i V g hg,actualPalmMarkedMixedBracketCoeffEval ρ hρ hρ1 p i V g hg] at h1
    have hh:=congrArg Complex.re h1
    unfold actualPalmTagGradientReal
    simpa [Complex.mul_re] using hh
  have he:=actualPalmMarkedCylinderBracketDensitySupportCongr ρ hρ hρ1 p V g hg hR η ξ
    (fun x hx=>h x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  simp_rw [hr,hm,he]

def actualPalmMarkedWeightedCorrectedBracketCoeff (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  let U:=actualPalmMarkedWeightedCorrectedBracketSupport V
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) U
    (fun m=>(actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g (actualCylinderMaskExtend U m):ℂ))

theorem actualPalmMarkedWeightedCorrectedBracketCoeffSupport (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆actualPalmMarkedWeightedCorrectedBracketSupport V→actualPalmMarkedWeightedCorrectedBracketCoeff ρ p k V g B=0:=
  actualCylinderCoefficientSupport _ _ _ _

theorem actualPalmMarkedWeightedCorrectedBracketCoeffEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmMarkedWeightedCorrectedBracketSupport V) (actualPalmMarkedWeightedCorrectedBracketCoeff ρ p k V g) η=
      (actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η:ℂ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=actualPalmMarkedWeightedCorrectedBracketSupport V
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold actualPalmMarkedWeightedCorrectedBracketCoeff
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  congr 1
  apply actualPalmMarkedWeightedCorrectedDensitySupportCongr ρ hρ hρ1 p k V g hg hR
  intro x hx
  simp [actualCylinderMaskExtend,hx]

#print axioms actualPalmMarkedWeightedCorrectedDensitySupportCongr
#print axioms actualPalmMarkedWeightedCorrectedBracketCoeffSupport
#print axioms actualPalmMarkedWeightedCorrectedBracketCoeffEval
end
end ASEPTwoPin
