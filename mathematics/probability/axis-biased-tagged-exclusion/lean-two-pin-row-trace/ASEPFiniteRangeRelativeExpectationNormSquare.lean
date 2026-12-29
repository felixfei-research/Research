import ASEPFiniteRangeCycleDirectionArrowSupport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeRelativeExpectationNormSquare (W:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:actualPalmCylinderSupClosure) (hW:actualPalmObservableSupport W (fun η=>(F:ActualPalmBoundedObservable) η)):
    asepFiniteRangeRelativeMaskRealExpectation W ρ (fun η=>‖(F:ActualPalmBoundedObservable) η‖^2)=
      ‖actualPalmSupClosureL2Map ρ hρ hρ1 F‖^2:=by
  let G:ActualPalmObservable:=fun η=>((‖(F:ActualPalmBoundedObservable) η‖^2:ℝ):ℂ)
  have hG:actualPalmObservableSupport W G:=by
    intro η ξ h
    unfold G
    have H:=hW η ξ h;dsimp only at H;rw [H]
  obtain ⟨M,hM⟩:=asepFiniteRangeLocalObservableBound W G hG
  have H:actualPalmSupLocalObservable W G hG M hM=actualPalmSupNormSquare F:=by apply Subtype.ext;apply lp.ext;rfl
  rw [asepFiniteRangeRelativeMaskRealExpectationEq]
  change (asepFiniteRangeRelativeMaskExpectation W ρ G).re=_
  unfold asepFiniteRangeRelativeMaskExpectation
  rw [←actualPalmSupLocalMeanWeight ρ hρ hρ1 W G hG M hM,H,actualPalmSupMeanNormSquare]

#print axioms asepFiniteRangeRelativeExpectationNormSquare
end
end ASEPTwoPin
