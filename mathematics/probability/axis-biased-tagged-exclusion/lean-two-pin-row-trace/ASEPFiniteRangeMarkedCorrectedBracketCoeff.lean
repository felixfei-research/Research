import ASEPFiniteRangeMarkedCorrectedCylinderDensity
import ASEPActualPalmMarkedCorrectedBracketCoeff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCorrectedBracketSupport (D:Finset Site) (V:Finset Site):Finset Site:=
  asepFiniteRangeMarkedCylinderBracketSupport D V∪(Finset.univ.biUnion (fun i:{z:Site // z∈D}=>asepFiniteRangeMarkedMixedBracketSupport D i V))∪
    Finset.univ.image (fun i:{z:Site // z∈D}=>squeezeSite i.val)

theorem asepFiniteRangeMarkedCorrectedDensitySupportCongr (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η ξ:Site→Bool)
    (h:∀x∈asepFiniteRangeMarkedCorrectedBracketSupport D V,η x=ξ x):
    asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g η=asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g ξ:=by
  rw [asepFiniteRangeMarkedCorrectedCylinderDensityExpansion D ρ p k V g hR,asepFiniteRangeMarkedCorrectedCylinderDensityExpansion D ρ p k V g hR]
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

def asepFiniteRangeMarkedCorrectedBracketCoeff (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  let U:=asepFiniteRangeMarkedCorrectedBracketSupport D V
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) U
    (fun m=>(asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g (actualCylinderMaskExtend U m):ℂ))

theorem asepFiniteRangeMarkedCorrectedBracketCoeffSupport (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆asepFiniteRangeMarkedCorrectedBracketSupport D V→asepFiniteRangeMarkedCorrectedBracketCoeff D ρ p k V g B=0:=
  actualCylinderCoefficientSupport _ _ _ _

theorem asepFiniteRangeMarkedCorrectedBracketCoeffEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeMarkedCorrectedBracketSupport D V) (asepFiniteRangeMarkedCorrectedBracketCoeff D ρ p k V g) η=
      (asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g η:ℂ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=asepFiniteRangeMarkedCorrectedBracketSupport D V
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold asepFiniteRangeMarkedCorrectedBracketCoeff
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  congr 1
  apply asepFiniteRangeMarkedCorrectedDensitySupportCongr D ρ hρ hρ1 p k V g hg hR
  intro x hx
  simp [actualCylinderMaskExtend,hx]

#print axioms asepFiniteRangeMarkedCorrectedDensitySupportCongr
#print axioms asepFiniteRangeMarkedCorrectedBracketCoeffSupport
#print axioms asepFiniteRangeMarkedCorrectedBracketCoeffEval
end
end ASEPTwoPin
