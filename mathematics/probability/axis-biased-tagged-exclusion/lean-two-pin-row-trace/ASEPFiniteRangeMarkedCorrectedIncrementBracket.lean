import ASEPFiniteRangeMarkedCorrectedUnitMoments
import ASEPFiniteRangeMarkedWeightedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedCorrectedIncrementBracketBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→
    let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
    0≤B t a-B s a∧B t a-B s a≤((t-s:NNReal):ℝ)*‖asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g‖:=by
  let G:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone D ρ hρ hρ1 p hp hpos k V g hg hR,
    asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
  intro s t hst
  dsimp only
  refine ⟨sub_nonneg.mpr (ha.2.2 hst),?_⟩
  rw [hb t,hb s]
  have H:=asepFiniteRangeMarkedSupIntegratedAdd D G s (t-s) a
  rw [add_tsub_cancel_of_le hst] at H
  rw [show asepFiniteRangeMarkedSupIntegrated D G 0 t a-asepFiniteRangeMarkedSupIntegrated D G 0 s a=asepFiniteRangeMarkedSupIntegrated D G s (t-s) a by linarith]
  exact (le_abs_self _).trans (asepFiniteRangeMarkedSupIntegratedBound D G s (t-s) a)

theorem asepFiniteRangeMarkedCorrectedIncrementBracketCancellation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (s t:NNReal) (hst:s≤t)
    (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) A):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
    let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
    (∫a in A,(M t a-M s a)^2-(B t a-B s a) ∂μ)=0:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  have hM:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty D ρ hρ hρ1 p hp hpos k V g hg
  have hB:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale D hD ρ hρ hρ1 p hp hpos k V g hg hR
  have hL(u:NNReal):MemLp (M u) 2 μ:=asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k V g u
  have hI(u:NNReal):Integrable (B u) μ:=by
    have hM2:= (memLp_two_iff_integrable_sq (hL u).aestronglyMeasurable).mp (hL u)
    have H:=hM2.sub (hB.2.1 u)
    have he:(fun a=>M u a^2-(M u a^2-B u a))=B u:=by funext a;ring
    exact he ▸ H
  apply asepGenericMartingaleSquareIncrement (asepFiniteRangeMarkedNaturalPastLE D s) μ (M s) (M t) (B s) (B t) (hL s) (hL t) (hI s) (hI t) (hM.1 s) _ _ A hA
  · intro C hC
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst C hC,sub_self]
  · intro C hC
    rw [integral_sub (hB.2.1 t).integrableOn (hB.2.1 s).integrableOn,hB.2.2 s t hst C hC,sub_self]

#print axioms asepFiniteRangeMarkedCorrectedIncrementBracketBound
#print axioms asepFiniteRangeMarkedCorrectedIncrementBracketCancellation
end
end ASEPTwoPin
