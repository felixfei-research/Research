import ASEPActualPalmMarkedL2AdaptiveLimitMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCompletedEnvMartingaleActual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hReal:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (k:Fin 2) (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)):
    ∃r:ℕ→ℕ,StrictMono r∧
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      (∀t,@StronglyMeasurable ActualPalmMarkedRealTimePath ℝ _ (actualPalmMarkedNaturalPast t) (M t))∧
      (∀t,∃hG:MemLp (M t) 2 μ,
        Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
        ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
        ‖actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖actualPalmRawTagArrowField ρ p k+u‖^2)∧
      (∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
        (∫a in B,M t a ∂μ)=∫a in B,M s a ∂μ)∧
      ∀ᵐa∂μ,∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,
        |actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-M t a|≤ε:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hC:=actualPalmMarkedCylinderArrowLimitEnergyCauchy ρ hρ hρ1 p hp hpos V g hg u hU
  obtain ⟨r,hr,hA⟩:=actualPalmMarkedEnergyCauchyUniformPathLimit ρ hρ hρ1 p hp hpos V g hg hReal hC
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  have hL:∀t:NNReal,∃hG:MemLp (M t) 2 μ,
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t)))∧
    ‖hG.toLp (M t)‖^2=(t:ℝ)*‖u‖^2∧
    ‖actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=(t:ℝ)*‖actualPalmRawTagArrowField ρ p k+u‖^2:=by
    intro t
    obtain ⟨Mt,hMt,hN,hCross⟩:=actualPalmMarkedCylinderL2ArrowLimitCovariance ρ hρ hρ1 p hp hpos k V g hg hReal u hU t
    have hAE:∀ᵐa∂μ,CauchySeq (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a):=by
      filter_upwards [hA] with a ha
      exact ha.1 t
    obtain ⟨hG,hEq⟩:=actualPalmMarkedCompletedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g r t Mt (hMt.comp hr.tendsto_atTop) hAE
    change MemLp (M t) 2 μ at hG
    change hG.toLp (M t)=Mt at hEq
    refine ⟨hG,?_⟩
    rw [hEq]
    exact ⟨hMt,hN,actualPalmMarkedCorrectedTerminalVariance ρ hρ hρ1 p hp hpos k t u Mt hN hCross⟩
  refine ⟨r,hr,fun t=>actualPalmMarkedCompletedEnvMartingaleAdapted ρ p V g r t,hL,?_,?_⟩
  · intro s t hst B hB
    obtain ⟨hGs,hLs,_,_⟩:=hL s
    obtain ⟨hGt,hLt,_,_⟩:=hL t
    have hB':MeasurableSet B:=actualPalmMarkedNaturalPastLE s B hB
    have Hs:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>actualPalmMarkedEnvMartingale ρ p (V n) (g n) s)
      (fun n=>actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) s) (M s) hGs hLs
    have Ht:=actualPalmL2SetIntegralLimit μ B hB' (fun n=>actualPalmMarkedEnvMartingale ρ p (V n) (g n) t)
      (fun n=>actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) t) (M t) hGt hLt
    apply tendsto_nhds_unique Ht
    apply Hs.congr'
    filter_upwards [] with n
    exact ((actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)).2.2 s t hst B hB).symm
  · filter_upwards [hA] with a ha
    exact ha.2

#print axioms actualPalmMarkedCompletedEnvMartingaleActual
end
end ASEPTwoPin
