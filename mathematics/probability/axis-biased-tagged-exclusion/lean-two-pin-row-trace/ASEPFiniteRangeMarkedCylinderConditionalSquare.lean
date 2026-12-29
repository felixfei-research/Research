import ASEPFiniteRangeMarkedCylinderBracketMartingale
import ASEPActualPalmBoundedMartingaleFourthStep
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCylinderConditionalSquare (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (s d:NNReal)
    (W:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hW:@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D s) W)
    (K:ℝ) (hK:0≤K)
    (hB:∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,0≤W a∧W a≤K):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
    let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
    (∫a,W a*(M (s+d) a-M s a)^2 ∂μ)≤(d:ℝ)*C*(∫a,W a ∂μ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let I:=fun a=>M (s+d) a-M s a
  let J:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) s d
  let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
  have hI:=((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)).sub
    (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s))
  have hI2:Integrable (fun a=>I a^2) μ:=(memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
  have hJ:Integrable J μ:=asepFiniteRangeMarkedSupIntegratedIntegrable D μ _ s d
  let R:=fun a=>I a^2-J a
  have hD:Integrable R μ:=hI2.sub hJ
  have hZero:∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,R a ∂μ=0:=by
    intro B hB
    have H:=asepFiniteRangeMarkedCylinderSquareMinusBracketIncrement D ρ hρ hρ1 p hp hpos V g hg s d B hB
    dsimp only at H
    rw [(asepFiniteRangeMarkedCylinderBracketSquareMartingale D hD0 ρ hρ hρ1 p hp hpos V g hg hR).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) B hB,sub_self] at H
    unfold R
    rw [integral_sub hI2.integrableOn hJ.integrableOn]
    have he:(fun a=>I a^2)=ᵐ[μ.restrict B] (fun a=>asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a^2):=by
      apply ae_restrict_of_ae
      filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
      change (M (s+d) a-M s a)^2=_
      rw [←ha s d]
    rw [integral_congr_ae he]
    exact H.symm
  have hAbs:∀ᵐa ∂μ,|W a|≤K:=by filter_upwards [hB] with a ha;rw [abs_of_nonneg ha.1];exact ha.2
  have hWD:=actualPalmBoundedPastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ R hD hZero W hW K hK hAbs
  have hWm:Measurable W:=hW.measurable.mono (asepFiniteRangeMarkedNaturalPastLE D s) le_rfl
  have hWI:Integrable W μ:=Integrable.of_bound hWm.aestronglyMeasurable K (by simpa [Real.norm_eq_abs] using hAbs)
  have hWI2:Integrable (fun a=>W a*I a^2) μ:=by
    apply Integrable.bdd_mul' hI2 hWm.aestronglyMeasurable
    exact hAbs
  have hWJ:Integrable (fun a=>W a*J a) μ:=by
    apply Integrable.bdd_mul' hJ hWm.aestronglyMeasurable
    exact hAbs
  unfold R at hWD
  simp_rw [mul_sub] at hWD
  rw [integral_sub hWI2 hWJ] at hWD
  change (∫a,W a*I a^2 ∂μ)≤(d:ℝ)*C*(∫a,W a ∂μ)
  rw [sub_eq_zero.mp hWD,←integral_const_mul]
  apply integral_mono_ae hWJ (hWI.const_mul _)
  filter_upwards [hB] with a ha
  have hJb: J a≤(d:ℝ)*C:=(le_abs_self _).trans (asepFiniteRangeMarkedSupIntegratedBound D _ s d a)
  exact (mul_le_mul_of_nonneg_left hJb ha.1).trans_eq (mul_comm _ _)

#print axioms asepFiniteRangeMarkedCylinderConditionalSquare
end
end ASEPTwoPin
