import ASEPFiniteRangeMarkedCorrectedBracketScaling
import ASEPActualPalmMarkedCorrectedCylinderBracketFull
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCorrectedCylinderBracketAdapted (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k V g t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
  let w:=asepFiniteRangeMarkedAxisJumpWeight D k
  have hR (i j:{z:Site // z∈D}):StronglyMeasurable (fun a=>w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a):=
    stronglyMeasurable_const.mul (asepFiniteRangeMarkedRawCountBracketAdapted D p i j t)
  have hM (i:{z:Site // z∈D}):StronglyMeasurable (fun a=>2*w i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a):=
    stronglyMeasurable_const.mul (asepFiniteRangeMarkedAdaptedSupIntegralMeasurable D _ t)
  have hS (S:Finset ({z:Site // z∈D})) (f:{z:Site // z∈D}→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hf:∀i,StronglyMeasurable (f i)):
      StronglyMeasurable (fun a=>∑i∈S,f i a):=by
    induction S using Finset.induction_on with
    | empty=>simpa using (stronglyMeasurable_const:StronglyMeasurable (fun _:(ASEPFiniteRangeMarkedRealTimePath D)=>(0:ℝ)))
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hf i).add ih
  exact ((hS univ (fun i a=>∑j:{z:Site // z∈D},w i*w j*asepFiniteRangeMarkedRawCountBracket D p i j t a)
    (fun i=>hS univ _ (hR i))).add (hS (Finset.univ:Finset ({z:Site // z∈D})) (fun i a=>2*w i*asepFiniteRangeMarkedMixedBracket D ρ p i V g t a) hM)).add (asepFiniteRangeMarkedCylinderBracketAdapted D ρ p V g t)

theorem asepFiniteRangeMarkedCorrectedCylinderBracketFull (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g
    let B:=asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k V g
    let c:=‖asepFiniteRangeRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
    (∀t,MemLp (M t) 2 μ)∧
    (∀t,@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (B t))∧
    asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(M t a)^2-B t a)∧
    (∀ᵐa∂μ,(B 0 a=0)∧Continuous (fun t=>B t a)∧Monotone (fun t=>B t a)∧∀t:NNReal,
      B t a=∫v in 0..(t:ℝ),asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal))∧
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*B T.toNNReal a-c)^2 ∂μ) atTop (𝓝 0):=by
  dsimp only
  refine ⟨asepFiniteRangeMarkedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k V g,asepFiniteRangeMarkedCorrectedCylinderBracketAdapted D ρ p k V g,
    asepFiniteRangeMarkedCorrectedCylinderBracketMartingale D hD ρ hρ hρ1 p hp hpos k V g hg hR,?_,
    asepFiniteRangeMarkedCorrectedBracketScalingL2 D hD ρ hρ hρ1 p hp hpos k V g hg hR⟩
  filter_upwards [asepFiniteRangeMarkedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k V g hg hR,
    asepFiniteRangeMarkedCorrectedCylinderBracketIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
  exact ⟨ha.1,ha.2.1,ha.2.2,hb⟩

#print axioms asepFiniteRangeMarkedCorrectedCylinderBracketAdapted
#print axioms asepFiniteRangeMarkedCorrectedCylinderBracketFull
end
end ASEPTwoPin
