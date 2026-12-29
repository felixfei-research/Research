import ASEPActualPalmBoundedL4CountableMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmRightContinuousShift {Ω:Type*} (M:NNReal→Ω→ℝ) (a:Ω)
    (hM:∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a))) (r:NNReal):
    ∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M (r+v.toNNReal) a-M r a) (𝓝[≥] t)
      (𝓝 (M (r+t.toNNReal) a-M r a)):=by
  intro t ht
  have H:Tendsto (fun v:ℝ=>(r:ℝ)+v) (𝓝[≥] t) (𝓝[≥] ((r:ℝ)+t)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    change (r:ℝ)+t≤(r:ℝ)+v
    exact add_le_add_left (show t≤v from hv) (r:ℝ)
  have h:=(hM ((r:ℝ)+t) (add_nonneg r.2 ht)).comp H
  have h':Tendsto (fun v:ℝ=>M ((r:ℝ)+v).toNNReal a) (𝓝[≥] t) (𝓝 (M ((r:ℝ)+t).toNNReal a)):=h
  rw [Real.toNNReal_add (r:=(r:ℝ)) (p:=t) r.2 ht,Real.toNNReal_coe] at h'
  apply (h'.sub tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change M ((r:ℝ)+v).toNNReal a-M r a=M (r+v.toNNReal) a-M r a
  rw [Real.toNNReal_add (r:=(r:ℝ)) (p:=v) r.2 (ht.trans (show t≤v from hv)),Real.toNNReal_coe]

theorem actualPalmMarkedCylinderIntervalFourthMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (r T:NNReal) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let M:=actualPalmMarkedEnvMartingale ρ p V g
    let K:=actualPalmMarkedCylinderIncrementBoundConst ρ p V g
    let C:=‖actualPalmMarkedCylinderBracketObs ρ p V g‖
    μ {a|∃t:NNReal,t≤T∧ε < |M (r+t) a-M r a| }≤
      ENNReal.ofReal ((4*C^2*(T:ℝ)^2+3*K^2*C*(T:ℝ))/ε^4):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  let F:=fun t a=>M (r+t) a-M r a
  let ms:=fun t=>actualPalmMarkedNaturalPast (r+t)
  let S:=actualPalmDenseMaximalTimes T
  obtain ⟨times,he⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range (show S.Nonempty from ⟨⟨T,le_rfl⟩,Or.inr rfl⟩)
  have hM:=actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hg
  have hf:∀t:NNReal,@StronglyMeasurable _ ℝ _ (ms t) (F t):=fun t=>(hM.1 _).sub ((hM.1 r).mono (actualPalmMarkedNaturalPastMono (le_add_of_nonneg_right (zero_le t))))
  have hMar:∀t:{s:NNReal//s≤T},∀B,@MeasurableSet _ (ms t.1) B→∫a in B,F T a-F t.1 a ∂μ=0:=by
    intro t B hB
    have hI:∀v,Integrable (F v) μ:=fun v=>(hM.2.1 _).sub (hM.2.1 _)
    rw [integral_sub (hI T).integrableOn (hI t.1).integrableOn]
    unfold F
    rw [integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      integral_sub (hM.2.1 _).integrableOn (hM.2.1 r).integrableOn,
      hM.2.2 (r+t.1) (r+T) (add_le_add_left t.2 _) B hB,sub_self]
  let B:=2*‖actualPalmMarkedEnvCylinder ρ V g‖+(T:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖
  have hB:0≤B:=by unfold B;positivity
  have hBound:∀ᵐa ∂μ,∀t≤T,|F t a|≤B:=by
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    intro t ht
    have H:=actualPalmMarkedEnvDynkinIncrementBound ρ p V g r t a
    rw [←ha r t] at H
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (norm_nonneg _)) _)
  have H:=actualPalmBoundedL4CountableTimeMaximal μ (fun t:{s:NNReal//s≤T}=>ms t.1)
    (fun t u htu=>actualPalmMarkedNaturalPastMono (add_le_add_left (show t.1≤u.1 from htu) r)) (fun t=>actualPalmMarkedNaturalPastLE _)
    (fun t=>F t.1) (F T) ((hf T).mono (actualPalmMarkedNaturalPastLE _)) B hB
    (fun t=>hBound.mono (fun a ha=>⟨ha _ t.2,ha T le_rfl⟩)) (hBound.mono (fun a ha=>ha T le_rfl))
    (fun t=>hf t.1) hMar ε hε times
  have hH:μ {a|∃t:NNReal,t≤T∧ε < |F t a| }≤μ {a|∃n:ℕ,ε < |F (times n).1 a| }:=by
    apply measure_mono_ae
    filter_upwards [actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos V g] with a hm ha
    obtain ⟨s,hs,h⟩:=(actualPalmDenseMaximalTimesHit F a T ε (actualPalmRightContinuousShift M a hm r)).mp ha
    rw [he] at hs
    obtain ⟨n,rfl⟩:=hs
    exact ⟨n,h⟩
  apply (hH.trans H).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have H4:=actualPalmMarkedCylinderIncrementFourthBound ρ hρ hρ1 p hp hpos V g hg hR r (r+T) (le_add_of_nonneg_right (zero_le _))
  dsimp only at H4
  rw [add_tsub_cancel_left] at H4
  exact H4

#print axioms actualPalmRightContinuousShift
#print axioms actualPalmMarkedCylinderIntervalFourthMaximal
end
end ASEPTwoPin
