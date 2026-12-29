import ASEPActualPalmMarkedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCylinderBracketContinuousMonotone (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      (actualPalmMarkedCylinderBracket ρ p V g 0 a=0)∧
      Continuous (fun t=>actualPalmMarkedCylinderBracket ρ p V g t a)∧
      Monotone (fun t=>actualPalmMarkedCylinderBracket ρ p V g t a):=by
  let G:=actualPalmMarkedCylinderBracketObs ρ p V g
  filter_upwards [actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha
  have he:(fun t=>actualPalmMarkedCylinderBracket ρ p V g t a)=fun t=>actualPalmMarkedSupIntegrated G 0 t a:=funext ha
  rw [show actualPalmMarkedCylinderBracket ρ p V g 0 a=actualPalmMarkedSupIntegrated G 0 0 a from ha 0,he]
  refine ⟨by simp [actualPalmMarkedSupIntegrated],?_,?_⟩
  have hLip:LipschitzWith ⟨‖G‖,norm_nonneg _⟩ (fun t:NNReal=>actualPalmMarkedSupIntegrated G 0 t a):=by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,NNReal.dist_eq]
    rcases le_total s t with h|h
    · let d:=t-s
      have ht:s+d=t:=add_tsub_cancel_of_le h
      have H:=actualPalmMarkedSupIntegratedAdd G s d a
      rw [ht] at H
      rw [show actualPalmMarkedSupIntegrated G 0 s a-actualPalmMarkedSupIntegrated G 0 t a= -actualPalmMarkedSupIntegrated G s d a by linarith only [H],abs_neg]
      have he':(d:ℝ)=((t:ℝ)-(s:ℝ)):=NNReal.coe_sub h
      rw [abs_sub_comm (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact (actualPalmMarkedSupIntegratedBound G s d a).trans_eq (by change (d:ℝ)*‖G‖=‖G‖*_;rw [he'];ring)
    · let d:=s-t
      have ht:t+d=s:=add_tsub_cancel_of_le h
      have H:=actualPalmMarkedSupIntegratedAdd G t d a
      rw [ht] at H
      rw [show actualPalmMarkedSupIntegrated G 0 s a-actualPalmMarkedSupIntegrated G 0 t a=actualPalmMarkedSupIntegrated G t d a by linarith only [H]]
      have he':(d:ℝ)=((s:ℝ)-(t:ℝ)):=NNReal.coe_sub h
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact (actualPalmMarkedSupIntegratedBound G t d a).trans_eq (by change (d:ℝ)*‖G‖=‖G‖*_;rw [he'];ring)
  · exact hLip.continuous
  · intro s t hst
    let d:=t-s
    have ht:s+d=t:=add_tsub_cancel_of_le hst
    have H:=actualPalmMarkedSupIntegratedAdd G s d a
    rw [ht] at H
    have hN:0≤actualPalmMarkedSupIntegrated G s d a:=by
      unfold actualPalmMarkedSupIntegrated G
      apply intervalIntegral.integral_nonneg d.2
      intro v hv
      rw [actualPalmMarkedCylinderBracketObsEval ρ hρ hρ1 p V g hg hR]
      exact actualPalmMarkedCylinderBracketDensityNonnegative ρ p hp V g _
    linarith

theorem actualPalmMarkedCylinderBracketAdapted (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedCylinderBracket ρ p V g t):=
  actualPalmMarkedAdaptedSupIntegralMeasurable _ t

#print axioms actualPalmMarkedCylinderBracketContinuousMonotone
#print axioms actualPalmMarkedCylinderBracketAdapted
end
end ASEPTwoPin
