import ASEPFiniteRangeMarkedRawMartingaleRightContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCompletedEnvZero (D:Finset Site) (ρ:ℝ) (p:Site→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r 0 a=0:=by
  have H(n:ℕ):asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) 0 a=0:=by
    simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral]
  unfold asepFiniteRangeMarkedCompletedEnvMartingale
  have hc:CauchySeq (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) 0 a):=
    (show Tendsto (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) 0 a) atTop (𝓝 0) by simp_rw [H];exact tendsto_const_nhds).cauchySeq
  apply tendsto_nhds_unique (actualPalmPointwiseRealLimitTendsto _ a hc)
  simp_rw [H];exact tendsto_const_nhds

theorem asepFiniteRangeMarkedCorrectedCadlagZeroAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a-
        asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a|≤ε):
    let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p k t a+asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      X 0 a=0∧
      (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a)))∧
      (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] t) (𝓝 L)):=by
  intro X
  have h0:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀i:{z:Site // z∈D},asepFiniteRangeMarkedCompensatedCount D p i 0 a=0:=by
    rw [ae_all_iff]
    intro i
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i] with a h0 ha
    simp [asepFiniteRangeMarkedCompensatedCount,h0,ha 0,asepFiniteRangeMarkedIntegratedRate]
  filter_upwards [h0,asepFiniteRangeMarkedRawMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos k,
    asepFiniteRangeMarkedRawJumpLeftBound D ρ hρ hρ1 p hp hpos k,asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 p hp hpos V g r hA] with a hzero hR hL hM
  refine ⟨?_,fun t ht=>(hR t ht).add (hM.1 t ht),?_⟩
  · simp [X,asepFiniteRangeMarkedAxisRawMartingale,hzero,asepFiniteRangeMarkedCompletedEnvZero]
  · intro t ht
    obtain ⟨L,hL,_⟩:=hL t ht
    obtain ⟨Z,hZ⟩:=hM.2 t ht
    exact ⟨L+Z,hL.add hZ⟩
#print axioms asepFiniteRangeMarkedCompletedEnvZero
#print axioms asepFiniteRangeMarkedCorrectedCadlagZeroAE
end
end ASEPTwoPin
