import ASEPFiniteRangeCycleGlobalRelativeSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeRelativeExpectationSupportIndependent (W U:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:ActualPalmObservable) (hW:actualPalmObservableSupport W F) (hU:actualPalmObservableSupport U F):
    asepFiniteRangeRelativeMaskExpectation W ρ F=asepFiniteRangeRelativeMaskExpectation U ρ F:=by
  obtain ⟨M,hM⟩:=asepFiniteRangeLocalObservableBound W F hW
  have H:actualPalmSupLocalObservable W F hW M hM=actualPalmSupLocalObservable U F hU M hM:=by apply Subtype.ext;apply lp.ext;rfl
  unfold asepFiniteRangeRelativeMaskExpectation
  rw [←actualPalmSupLocalMeanWeight ρ hρ hρ1 W F hW M hM,
      ←actualPalmSupLocalMeanWeight ρ hρ hρ1 U F hU M hM,H]

theorem asepFiniteRangeRelativeExpectationPairInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V U W:Finset Site) (f g:Finset Site→ℂ) (hf:∀B,¬B⊆V→f B=0) (hg:∀B,¬B⊆U→g B=0)
    (hW:actualPalmObservableSupport W (fun η=>star (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V f η)*
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U g η)):
    asepFiniteRangeRelativeMaskExpectation W ρ (fun η=>star (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V f η)*
      actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U g η)=inner ℂ (actualPalmCylinderLp V f hf) (actualPalmCylinderLp U g hg):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:ActualPalmObservable:=fun η=>star (actualCylinderEval ρ s V f η)*actualCylinderEval ρ s U g η
  have hU:actualPalmObservableSupport (V∪U) F:=by
    intro η ξ h
    unfold F
    rw [actualCylinderEvalSupportCongr ρ s V f η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),
        actualCylinderEvalSupportCongr ρ s U g η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))]
  change asepFiniteRangeRelativeMaskExpectation W ρ F=_
  rw [asepFiniteRangeRelativeExpectationSupportIndependent W (V∪U) ρ hρ hρ1 F hW hU]
  let P:=actualPalmSupLocalPair V U (actualCylinderEval ρ s V f) (actualCylinderEval ρ s U g)
      (actualPalmCylinderEvalObservableSupport ρ s V f) (actualPalmCylinderEvalObservableSupport ρ s U g)
      _ _ (actualPalmCylinderUniformBoundEval ρ s V f) (actualPalmCylinderUniformBoundEval ρ s U g)
  obtain ⟨M,hM⟩:=asepFiniteRangeLocalObservableBound (V∪U) F hU
  have HP:actualPalmSupLocalObservable _ F hU M hM=P:=by apply Subtype.ext;apply lp.ext;rfl
  unfold asepFiniteRangeRelativeMaskExpectation
  rw [←actualPalmSupLocalMeanWeight ρ hρ hρ1 _ F hU M hM,HP]
  exact actualPalmSupLocalPairInner ρ hρ hρ1 V U f g hf hg

#print axioms asepFiniteRangeRelativeExpectationSupportIndependent
#print axioms asepFiniteRangeRelativeExpectationPairInner
end
end ASEPTwoPin
