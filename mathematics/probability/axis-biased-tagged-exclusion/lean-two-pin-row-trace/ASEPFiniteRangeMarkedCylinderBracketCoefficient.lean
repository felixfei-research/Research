import ASEPFiniteRangeMarkedCylinderLocalBracketDensity
import ASEPActualPalmMarkedCylinderBracketCoefficient
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCylinderBracketSupport (D:Finset Site) (V:Finset Site):Finset Site:=V∪asepFiniteRangeCylinderSupport D V

def asepFiniteRangeMarkedCylinderBracketCoeff (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  let U:=asepFiniteRangeMarkedCylinderBracketSupport D V
  actualCylinderCoefficientOfObservable ρ (Real.sqrt (ρ*(1-ρ))) U
    (fun m=>((asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g (actualCylinderMaskExtend U m)):ℂ))

theorem asepFiniteRangeMarkedCylinderBracketCoeffSupport (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆asepFiniteRangeMarkedCylinderBracketSupport D V→asepFiniteRangeMarkedCylinderBracketCoeff D ρ p V g B=0:=
  actualCylinderCoefficientSupport _ _ _ _

theorem asepFiniteRangeMarkedCylinderBracketDensitySupportCongr (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η ξ:Site→Bool)
    (h:∀x∈asepFiniteRangeMarkedCylinderBracketSupport D V,η x=ξ x):
    asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η=asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g ξ:=by
  rw [asepFiniteRangeMarkedCylinderBracketDensityGenerator D ρ hρ hρ1 p V g hg hR η,
    asepFiniteRangeMarkedCylinderBracketDensityGenerator D ρ hρ hρ1 p V g hg hR ξ]
  have hV:∀x∈V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_left _ hx)
  have hU:∀x∈asepFiniteRangeCylinderSupport D V,η x=ξ x:=fun x hx=>h x (Finset.mem_union_right _ hx)
  rw [actualCylinderEvalSupportCongr _ _ V g η ξ hV,
    actualCylinderEvalSupportCongr _ _ (asepFiniteRangeCylinderSupport D V) _ η ξ hU,
    actualCylinderEvalSupportCongr _ _ (asepFiniteRangeCylinderSupport D V) _ η ξ hU]

theorem asepFiniteRangeMarkedCylinderBracketCoeffEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeMarkedCylinderBracketSupport D V) (asepFiniteRangeMarkedCylinderBracketCoeff D ρ p V g) η=
      (asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η:ℂ):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let U:=asepFiniteRangeMarkedCylinderBracketSupport D V
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold asepFiniteRangeMarkedCylinderBracketCoeff
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  congr 1
  apply asepFiniteRangeMarkedCylinderBracketDensitySupportCongr D ρ hρ hρ1 p V g hg hR
  intro x hx
  simp [actualCylinderMaskExtend,hx]

theorem asepFiniteRangeMarkedSupIntegratedL2 (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (G:(asepFiniteRangeMarkedSupClosure D)) (s T:NNReal):
    MemLp (asepFiniteRangeMarkedSupIntegrated D G s T) 2 μ:=MemLp.of_bound
      (asepFiniteRangeMarkedSupIntegratedMeasurable D G s T).aestronglyMeasurable ((T:ℝ)*‖G‖)
      (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact asepFiniteRangeMarkedSupIntegratedBound D G s T a)

theorem asepFiniteRangeMarkedCylinderEndpointL2 (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsFiniteMeasure μ]
    (G:(asepFiniteRangeMarkedSupClosure D)) (T:NNReal):
    MemLp (fun a=>(G.1 (asepFiniteRangeMarkedJointRegularization D a T)).re) 2 μ:=MemLp.of_bound
      (Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D G).comp (asepFiniteRangeMarkedJointRegularizationMeasurable D T))).stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))

#print axioms asepFiniteRangeMarkedSupIntegratedL2
#print axioms asepFiniteRangeMarkedCylinderEndpointL2
#print axioms asepFiniteRangeMarkedCylinderBracketCoeffSupport
#print axioms asepFiniteRangeMarkedCylinderBracketDensitySupportCongr
#print axioms asepFiniteRangeMarkedCylinderBracketCoeffEval
end
end ASEPTwoPin
