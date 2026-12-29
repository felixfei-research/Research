import ASEPFiniteRangeMarkedCylinderFourthMoment
import ASEPActualPalmMarkedCylinderIntervalFourthMaximal
import ASEPActualPalmBoundedL4CountableMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCylinderIntervalFourthMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (r T:NNReal) (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
    let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
    let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
    μ {a|∃t:NNReal,t≤T∧ε < |M (r+t) a-M r a| }≤
      ENNReal.ofReal ((4*C^2*(T:ℝ)^2+3*K^2*C*(T:ℝ))/ε^4):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  let F:=fun t a=>M (r+t) a-M r a
  let ms:=fun t=>asepFiniteRangeMarkedNaturalPast D (r+t)
  let S:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show S.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hM:=asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg
  have hf:∀t:NNReal,@StronglyMeasurable _ ℝ _ (ms t) (F t):=fun t=>(hM.1 _).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono D (le_add_of_nonneg_right (zero_le t))))
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (ms t.1) B→∫a in B,F T a-F t.1 a ∂μ=0:=by
    intro t B hB
    have hI:∀v,Integrable (F v) μ:=fun v=>(hM.2.1 _).sub (hM.2.1 _)
    rw [integral_sub (hI T).integrableOn (hI t.1).integrableOn]
    unfold F
    rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      hM.2.2 (r+t.1) (r+T) (add_le_add_left t.2 _) B hB,sub_self]
  let B:=2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(T:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  have hB:0≤B:=by unfold B;positivity
  have hBound:∀ᵐa ∂μ,∀t≤T,|F t a|≤B:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    intro t ht
    have H:=asepFiniteRangeMarkedEnvDynkinIncrementBound D ρ p V g r t a
    rw [←ha r t] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (norm_nonneg _)) _)
  have H:=actualPalmBoundedL4CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono D (add_le_add_left (show t.1≤u.1 from htu) r)) (fun t=>asepFiniteRangeMarkedNaturalPastLE D _)
    (fun t=>F t.1) (F T) ((hf T).mono (asepFiniteRangeMarkedNaturalPastLE D _)) B hB
    (fun t=>hBound.mono (fun a ha=>⟨ha _ t.2,ha T le_rfl⟩)) (hBound.mono (fun a ha=>ha T le_rfl))
    (fun t=>hf t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃n:ℕ,ε < |F (times n).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos V g] with a hm ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε (actualPalmRightContinuousShift M a hm r)).mp ha
    rw [he] at hs
    obtain ⟨n,rfl⟩:=hs
    exact ⟨n,h⟩
  apply (hH.trans H).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have H4:=asepFiniteRangeMarkedCylinderIncrementFourthBound D hD ρ hρ hρ1 p hp hpos V g hg hR r (r+T) (le_add_of_nonneg_right (zero_le _))
  dsimp only at H4
  rw [add_tsub_cancel_left] at H4
  exact H4

#print axioms asepFiniteRangeMarkedCylinderIntervalFourthMaximal
end
end ASEPTwoPin
