import ASEPActualPalmMarkedCorrectedBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCorrectedCylinderBracketAdapted (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCorrectedCylinderBracket ρ p k V g t):=by
  letI:MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
  let w:=actualPalmMarkedAxisJumpWeight k
  have hR (i j:Fin 4):StronglyMeasurable (fun a=>w i*w j*actualPalmMarkedRawCountBracket p i j t a):=
    stronglyMeasurable_const.mul (actualPalmMarkedRawCountBracketAdapted p i j t)
  have hM (i:Fin 4):StronglyMeasurable (fun a=>2*w i*actualPalmMarkedMixedBracket ρ p i V g t a):=
    stronglyMeasurable_const.mul (actualPalmMarkedAdaptedSupIntegralMeasurable _ t)
  have hS (S:Finset (Fin 4)) (f:Fin 4→ActualPalmMarkedRealTimePath→ℝ) (hf:∀i,StronglyMeasurable (f i)):
      StronglyMeasurable (fun a=>∑i∈S,f i a):=by
    induction S using Finset.induction_on with
    | empty=>simpa using (stronglyMeasurable_const:StronglyMeasurable (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)))
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hf i).add ih
  exact ((hS univ (fun i a=>∑j:Fin 4,w i*w j*actualPalmMarkedRawCountBracket p i j t a)
    (fun i=>hS univ _ (hR i))).add (hS (Finset.univ:Finset (Fin 4)) (fun i a=>2*w i*actualPalmMarkedMixedBracket ρ p i V g t a) hM)).add (actualPalmMarkedCylinderBracketAdapted ρ p V g t)

theorem actualPalmMarkedCorrectedCylinderBracketFull (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let M:=actualPalmMarkedCorrectedCylinderMartingale ρ p k V g
    let B:=actualPalmMarkedCorrectedCylinderBracket ρ p k V g
    let c:=‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2
    (∀t,MemLp (M t) 2 μ)∧
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (B t))∧
    actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(M t a)^2-B t a)∧
    (∀ᵐa∂μ,(B 0 a=0)∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)∧∀t:NNReal,
      B t a=∫v in 0..(t:ℝ),actualPalmMarkedCorrectedCylinderDensity ρ p k V g (actualPalmMarkedEnvRegularization a v.toNNReal))∧
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*B T.toNNReal a-c)^2 ∂μ) atTop (𝓝 0):=by
  dsimp only
  refine ⟨actualPalmMarkedCorrectedCylinderL2 ρ hρ hρ1 p hp hpos k V g,actualPalmMarkedCorrectedCylinderBracketAdapted ρ p k V g,
    actualPalmMarkedCorrectedCylinderBracketMartingale ρ hρ hρ1 p hp hpos k V g hg hR,?_,
    actualPalmMarkedCorrectedBracketScalingL2 ρ hρ hρ1 p hp hpos k V g hg hR⟩
  filter_upwards [actualPalmMarkedCorrectedBracketContinuousMonotone ρ hρ hρ1 p hp hpos k V g hg hR,
    actualPalmMarkedCorrectedCylinderBracketIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
  exact ⟨ha.1,ha.2.1,ha.2.2,hb⟩

#print axioms actualPalmMarkedCorrectedCylinderBracketAdapted
#print axioms actualPalmMarkedCorrectedCylinderBracketFull
end
end ASEPTwoPin
