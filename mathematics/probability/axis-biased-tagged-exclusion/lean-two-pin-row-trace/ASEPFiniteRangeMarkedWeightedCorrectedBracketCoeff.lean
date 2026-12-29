import ASEPFiniteRangeMarkedWeightedCorrectedCylinderDensity
import ASEPActualPalmMarkedCorrectedBracketCoeff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedWeightedCorrectedBracketSupport (D:Finset Site) (V:Finset Site):Finset Site:=
  asepFiniteRangeMarkedCylinderBracketSupport D V∪(Finset.univ.biUnion (fun i:{z:Site // z∈D}=>asepFiniteRangeMarkedMixedBracketSupport D i V))∪
    Finset.univ.image (fun i:{z:Site // z∈D}=>squeezeSite i.val)

theorem asepFiniteRangeMarkedWeightedCorrectedDensitySupportCongr (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η ξ:Site→Bool)
    (h:∀x∈asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V,η x=ξ x):
    asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η=asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g ξ:=by
  rw [asepFiniteRangeMarkedWeightedCorrectedCylinderDensityExpansion D ρ p k V g hR,asepFiniteRangeMarkedWeightedCorrectedCylinderDensityExpansion D ρ p k V g hR]
  have hr (i:{z:Site // z∈D}):asepFiniteRangeTagRateEnv D p i η=asepFiniteRangeTagRateEnv D p i ξ:=by
    have H:=h (squeezeSite i.val) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    unfold asepFiniteRangeTagRateEnv asepFiniteRangeMarkedRate asepFiniteRangeArrowGate
    dsimp only
    rw [H]
  have hm (i:{z:Site // z∈D}):asepFiniteRangeTagGradientReal D (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η=
      asepFiniteRangeTagGradientReal D (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i ξ:=by
    have H:∀x∈asepFiniteRangeMarkedMixedBracketSupport D i V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))
    have h1:=actualCylinderEvalSupportCongr ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeMarkedMixedBracketSupport D i V) (asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g) η ξ H
    rw [asepFiniteRangeMarkedMixedBracketCoeffEval D ρ hρ hρ1 p i V g hg,asepFiniteRangeMarkedMixedBracketCoeffEval D ρ hρ hρ1 p i V g hg] at h1
    have hh:=congrArg Complex.re h1
    unfold asepFiniteRangeTagGradientReal
    simpa [Complex.mul_re] using hh
  have he:=asepFiniteRangeMarkedCylinderBracketDensitySupportCongr D ρ hρ hρ1 p V g hg hR η ξ
    (fun x hx=>h x (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  simp_rw [hr,hm,he]

def asepFiniteRangeMarkedWeightedCorrectedBracketCoeff (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  let U:=asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) U
    (fun m=>(asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g (actualCylinderMaskExtend U m):ℂ))

theorem asepFiniteRangeMarkedWeightedCorrectedBracketCoeffSupport (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V→asepFiniteRangeMarkedWeightedCorrectedBracketCoeff D ρ p k V g B=0:=
  actualCylinderCoefficientSupport _ _ _ _

theorem asepFiniteRangeMarkedWeightedCorrectedBracketCoeffEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V) (asepFiniteRangeMarkedWeightedCorrectedBracketCoeff D ρ p k V g) η=
      (asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η:ℂ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold asepFiniteRangeMarkedWeightedCorrectedBracketCoeff
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  congr 1
  apply asepFiniteRangeMarkedWeightedCorrectedDensitySupportCongr D ρ hρ hρ1 p k V g hg hR
  intro x hx
  simp [actualCylinderMaskExtend,hx]

#print axioms asepFiniteRangeMarkedWeightedCorrectedDensitySupportCongr
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketCoeffSupport
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketCoeffEval
end
end ASEPTwoPin
