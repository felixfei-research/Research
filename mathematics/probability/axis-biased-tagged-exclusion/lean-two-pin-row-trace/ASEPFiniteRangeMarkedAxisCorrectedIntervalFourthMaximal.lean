import ASEPFiniteRangeMarkedWeightedCorrectedIntervalL4
import ASEPGenericL4CountableMaximal
import ASEPFiniteRangeMarkedRawMartingaleRightContinuous
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
theorem asepFiniteRangeMarkedAxisCorrectedIntervalFourthMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p (asepFiniteRangeMarkedAxisJumpWeight D k) V g
    ∃C:ℝ,0≤C∧∀r T:NNReal,∀ε:ℝ,0<ε→μ {a|∃t:NNReal,t≤T∧ε < |M (r+t) a-M r a| }≤
      ENNReal.ofReal (C*((T:ℝ)+2)^2/ε^4):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p (asepFiniteRangeMarkedAxisJumpWeight D k) V g
  obtain ⟨C,hC,hL4⟩:=asepFiniteRangeMarkedWeightedCorrectedIntervalL4 D hD ρ hρ hρ1 p hp hpos (asepFiniteRangeMarkedAxisJumpWeight D k) V g hg hR
  refine ⟨C,hC,?_⟩
  intro r T ε hε
  let F:=fun t a=>M (r+t) a-M r a
  let ms:=fun t=>asepFiniteRangeMarkedNaturalPast D (r+t)
  let S:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show S.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hM:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty D ρ hρ hρ1 p hp hpos (asepFiniteRangeMarkedAxisJumpWeight D k) V g hg
  have hf:∀t:NNReal,@StronglyMeasurable _ ℝ _ (ms t) (F t):=fun t=>(hM.1 _).sub ((hM.1 r).mono (asepFiniteRangeMarkedNaturalPastMono D (le_add_of_nonneg_right (zero_le t))))
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (ms t.1) B→∫a in B,F T a-F t.1 a ∂μ=0:=by
    intro t B hB
    have hI:∀v,Integrable (F v) μ:=fun v=>(hM.2.1 _).sub (hM.2.1 _)
    rw [integral_sub (hI T).integrableOn (hI t.1).integrableOn]
    unfold F
    rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      hM.2.2 (r+t.1) (r+T) (add_le_add_left t.2 _) B hB,sub_self]
  have hL(v:NNReal):MemLp (F v) 4 μ:=(hL4 r v).1
  have H:=asepGenericL4CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>asepFiniteRangeMarkedNaturalPastMono D (add_le_add_left (show t.1≤u.1 from htu) r)) (fun t=>asepFiniteRangeMarkedNaturalPastLE D _)
    (fun t=>F t.1) (F T) ((hf T).mono (asepFiniteRangeMarkedNaturalPastLE D _))
    (fun t=>hL t.1) (hL T) (fun t=>hf t.1) hMar ε hε times
  have hRc:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)):=by
    filter_upwards [asepFiniteRangeMarkedRawMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos k,
      asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos V g] with a ha hb
    intro t ht
    have HH:∀s z,M s z=asepFiniteRangeMarkedAxisRawMartingale D p k s z+asepFiniteRangeMarkedEnvMartingale D ρ p V g s z:=by
      intro s z;unfold M asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale;rw [asepFiniteRangeMarkedWeightedRawAxis]
    simp_rw [HH]
    exact (ha t ht).add (hb t ht)
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃n:ℕ,ε < |F (times n).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [hRc] with a hm ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε (actualPalmRightContinuousShift M a hm r)).mp ha
    rw [he] at hs
    obtain ⟨n,rfl⟩:=hs
    exact ⟨n,h⟩
  apply (hH.trans H).trans
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hL4 r T).2 (by positivity))
#print axioms asepFiniteRangeMarkedAxisCorrectedIntervalFourthMaximal
end
end ASEPTwoPin
