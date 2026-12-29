import ASEPFiniteRangeMarkedWeightedCorrectedBracketObs
import ASEPActualPalmMarkedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      (asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g 0 a=0)∧
      Continuous (fun t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a)∧
      Monotone (fun t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a):=by
  let G:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  have he:(fun t=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a)=fun t=>asepFiniteRangeMarkedSupIntegrated D G 0 t a:=funext ha
  rw [show asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g 0 a=asepFiniteRangeMarkedSupIntegrated D G 0 0 a from ha 0,he]
  refine ⟨by simp [asepFiniteRangeMarkedSupIntegrated],?_,?_⟩
  have hLip:LipschitzWith ⟨‖G‖,norm_nonneg _⟩ (fun t:NNReal=>asepFiniteRangeMarkedSupIntegrated D G 0 t a):=by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,NNReal.dist_eq]
    rcases le_total s t with h|h
    · let d:=t-s
      have ht:s+d=t:=add_tsub_cancel_of_le h
      have H:=asepFiniteRangeMarkedSupIntegratedAdd D G s d a
      rw [ht] at H
      rw [show asepFiniteRangeMarkedSupIntegrated D G 0 s a-asepFiniteRangeMarkedSupIntegrated D G 0 t a= -asepFiniteRangeMarkedSupIntegrated D G s d a by linarith only [H],abs_neg]
      have he':(d:ℝ)=((t:ℝ)-(s:ℝ)):=NNReal.coe_sub h
      rw [abs_sub_comm (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact (asepFiniteRangeMarkedSupIntegratedBound D G s d a).trans_eq (by change (d:ℝ)*‖G‖=‖G‖*_;rw [he'];ring)
    · let d:=s-t
      have ht:t+d=s:=add_tsub_cancel_of_le h
      have H:=asepFiniteRangeMarkedSupIntegratedAdd D G t d a
      rw [ht] at H
      rw [show asepFiniteRangeMarkedSupIntegrated D G 0 s a-asepFiniteRangeMarkedSupIntegrated D G 0 t a=asepFiniteRangeMarkedSupIntegrated D G t d a by linarith only [H]]
      have he':(d:ℝ)=((s:ℝ)-(t:ℝ)):=NNReal.coe_sub h
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact (asepFiniteRangeMarkedSupIntegratedBound D G t d a).trans_eq (by change (d:ℝ)*‖G‖=‖G‖*_;rw [he'];ring)
  · exact hLip.continuous
  · intro s t hst
    let d:=t-s
    have ht:s+d=t:=add_tsub_cancel_of_le hst
    have H:=asepFiniteRangeMarkedSupIntegratedAdd D G s d a
    rw [ht] at H
    have hN:0≤asepFiniteRangeMarkedSupIntegrated D G s d a:=by
      unfold asepFiniteRangeMarkedSupIntegrated G
      apply intervalIntegral.integral_nonneg d.2
      intro v hv
      rw [asepFiniteRangeMarkedWeightedCorrectedBracketObsEval D ρ hρ hρ1 p k V g hg hR]
      exact asepFiniteRangeMarkedWeightedCorrectedCylinderDensityNonnegative D ρ p hp k V g _
    linarith


#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketContinuousMonotone
end
end ASEPTwoPin
