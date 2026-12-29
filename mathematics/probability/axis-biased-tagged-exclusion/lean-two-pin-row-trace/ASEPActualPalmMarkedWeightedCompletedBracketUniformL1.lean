import ASEPActualPalmMarkedWeightedCompletedCorrectedBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedWeightedCompletedBracketUniformL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (B:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hB:∀t,∃hB:MemLp (B t) 1 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _)))
    (ε:ℝ) (hε:0<ε):
    ∃N:ℕ,∀n≥N,∀T:NNReal,
      (∫a,|actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k (V n) (g n) T a-B T a|
        ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)≤(T:ℝ)*ε:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let q:=fun n=>G (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))
  let A:=actualPalmWeightedRawTagArrowField ρ p k
  obtain ⟨e,he,N,HN⟩:=actualPalmMarkedArrowYoungTail A u q hU ε hε
  refine ⟨N,fun n hn T=>?_⟩
  let F:=fun m=>actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k (V m) (g m) T
  let X:=fun m=>actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector ρ hρ hρ1 p hp hpos k (V m) (g m) (hg m) (hR m) T
  have hF (m:ℕ):MemLp (F m) 1 μ:=memLp_one_iff_integrable.mpr (actualPalmMarkedWeightedCorrectedBracketIntegrableMean ρ hρ hρ1 p hp hpos k (V m) (g m) (hg m) (hR m) T).1
  obtain ⟨hBT,hL⟩:=hB T
  have hLimit:Tendsto (fun m=>‖X n-X m‖) atTop (𝓝 ‖X n-hBT.toLp (B T)‖):=(tendsto_const_nhds.sub hL).norm
  have hI:‖X n-hBT.toLp (B T)‖≤(T:ℝ)*ε:=by
    apply le_of_tendsto hLimit
    filter_upwards [eventually_ge_atTop N] with m hm
    have H:=actualPalmMarkedWeightedCorrectedBracketDifferenceL1 ρ hρ hρ1 p hp hpos k (V n) (V m) (g n) (g m) (hg n) (hg m) (hR n) (hR m) T T le_rfl e he
    have hH:=H.trans (mul_le_mul_of_nonneg_left (HN n hn m hm).le T.2)
    unfold X actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector
    rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral]
    exact hH
  unfold X actualPalmMarkedWeightedCorrectedCylinderBracketL1Vector at hI
  rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral] at hI
  exact hI

#print axioms actualPalmMarkedWeightedCompletedBracketUniformL1
end
end ASEPTwoPin
