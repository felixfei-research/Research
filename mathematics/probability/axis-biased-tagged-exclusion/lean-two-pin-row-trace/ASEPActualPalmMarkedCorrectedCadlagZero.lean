import ASEPActualPalmMarkedRawMartingaleRightContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCompletedEnvZero (ρ:ℝ) (p:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedCompletedEnvMartingale ρ p V g r 0 a=0:=by
  have H(n:ℕ):actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) 0 a=0:=by
    simp [actualPalmMarkedEnvMartingale,actualPalmMarkedAdaptedSupIntegral]
  unfold actualPalmMarkedCompletedEnvMartingale
  have hc:CauchySeq (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) 0 a):=
    (show Tendsto (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) 0 a) atTop (𝓝 0) by simp_rw [H];exact tendsto_const_nhds).cauchySeq
  apply tendsto_nhds_unique (actualPalmPointwiseRealLimitTendsto _ a hc)
  simp_rw [H];exact tendsto_const_nhds

theorem actualPalmMarkedCorrectedCadlagZeroAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-
        actualPalmMarkedCompletedEnvMartingale ρ p V g r t a|≤ε):
    let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+actualPalmMarkedCompletedEnvMartingale ρ p V g r t a
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      X 0 a=0∧
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  intro X
  have h0:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀i:Fin 4,actualPalmMarkedCompensatedCount p i 0 a=0:=by
    rw [ae_all_iff];exact actualPalmMarkedRawMartingaleInitialZeroAE ρ hρ hρ1 p hp hpos
  filter_upwards [h0,actualPalmMarkedRawMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos k,
    actualPalmMarkedRawJumpLeftBound ρ hρ hρ1 p hp hpos k,actualPalmMarkedCompletedEnvCadlagAE ρ hρ hρ1 p hp hpos V g r hA] with a hzero hR hL hM
  refine ⟨?_,fun t ht=>(hR t ht).add (hM.1 t ht),?_⟩
  · simp [X,actualPalmMarkedAxisRawMartingale,hzero,actualPalmMarkedCompletedEnvZero]
  · intro t ht
    obtain ⟨L,hL,_⟩:=hL t ht
    obtain ⟨Z,hZ⟩:=hM.2 t ht
    exact ⟨L+Z,hL.add hZ⟩
#print axioms actualPalmMarkedCompletedEnvZero
#print axioms actualPalmMarkedCorrectedCadlagZeroAE
end
end ASEPTwoPin
