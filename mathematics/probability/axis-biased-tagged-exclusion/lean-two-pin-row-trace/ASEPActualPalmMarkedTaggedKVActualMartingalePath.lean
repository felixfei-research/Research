import ASEPActualPalmMarkedCompletedEnvJointMeasurable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedTaggedKVActualMartingalePath (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
      (u:ActualPalmArrowL2) (r:ℕ→ℕ),
      StrictMono r∧
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)-actualPalmTaggedDriftCloud ρ p k‖≤
        (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)∧
      Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>M z.2 z.1)∧
      (∀t,@StronglyMeasurable ActualPalmMarkedRealTimePath ℝ _ (actualPalmMarkedNaturalPast t) (M t))∧
      (∀t,∃hG:MemLp (M t) 2 μ,
        Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
        ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
        ‖actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖actualPalmRawTagArrowField ρ p k+u‖^2)∧
      (∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
        (∫a in B,M t a ∂μ)=∫a in B,M s a ∂μ)∧
      ∀ᵐa∂μ,
        (∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,
          |actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-M t a|≤ε)∧
        (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  obtain ⟨V,g,hg,u,hR,hMass,hDef,hU,_⟩:=actualPalmMarkedTaggedKVTerminalL2Limit ρ hρ hρ1 p hp hpos hx hy k hv
  obtain ⟨r,hr,hAd,hL,hM,hA⟩:=actualPalmMarkedCompletedEnvMartingaleActual ρ hρ hρ1 p hp hpos V g hg hR k u hU
  refine ⟨V,g,hg,u,r,hr,hR,hMass,hDef,hU,actualPalmMarkedCompletedEnvMartingaleJointMeasurable ρ p V g r,hAd,hL,hM,?_⟩
  filter_upwards [hA,actualPalmMarkedCompletedEnvCadlagAE ρ hρ hρ1 p hp hpos V g r hA] with a ha hc
  exact ⟨ha,hc⟩

#print axioms actualPalmMarkedTaggedKVActualMartingalePath
end
end ASEPTwoPin
