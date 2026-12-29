import ASEPFiniteRangeMarkedWeightedCompletedCorrectedBracketMartingale
import ASEPActualPalmMarkedCompletedBracketUniformL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedWeightedCompletedBracketUniformL1 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (B:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hB:∀t,∃hB:MemLp (B t) 1 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t) atTop (𝓝 (hB.toLp _)))
    (ε:ℝ) (hε:0<ε):
    ∃N:ℕ,∀n≥N,∀T:NNReal,
      (∫a,|asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V n) (g n) T a-B T a|
        ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤(T:ℝ)*ε:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  obtain ⟨e,he,N,HN⟩:=actualPalmMarkedArrowYoungTail A u q hU ε hε
  refine ⟨N,fun n hn T=>?_⟩
  let F:=fun m=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V m) (g m) T
  let X:=fun m=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V m) (g m) (hg m) (hR m) T
  have hF (m:ℕ):MemLp (F m) 1 μ:=memLp_one_iff_integrable.mpr (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k (V m) (g m) (hg m) (hR m) T).1
  obtain ⟨hBT,hL⟩:=hB T
  have hLimit:Tendsto (fun m=>‖X n-X m‖) atTop (𝓝 ‖X n-hBT.toLp (B T)‖):=(tendsto_const_nhds.sub hL).norm
  have hI:‖X n-hBT.toLp (B T)‖≤(T:ℝ)*ε:=by
    apply le_of_tendsto hLimit
    filter_upwards [eventually_ge_atTop N] with m hm
    have H:=asepFiniteRangeMarkedWeightedCorrectedBracketDifferenceL1 D hD ρ hρ hρ1 p hp hpos k (V n) (V m) (g n) (g m) (hg n) (hg m) (hR n) (hR m) T T le_rfl e he
    have hH:=H.trans (mul_le_mul_of_nonneg_left (HN n hn m hm).le T.2)
    unfold X asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector
    rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral]
    exact hH
  unfold X asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector at hI
  rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral] at hI
  exact hI

#print axioms asepFiniteRangeMarkedWeightedCompletedBracketUniformL1
end
end ASEPTwoPin
