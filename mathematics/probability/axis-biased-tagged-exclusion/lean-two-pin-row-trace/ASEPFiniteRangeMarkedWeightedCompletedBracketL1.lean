import ASEPFiniteRangeMarkedWeightedCompletedCorrectedBracketPath
import ASEPActualPalmMarkedCompletedBracketL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    Lp ℝ 1 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (memLp_one_iff_integrable.mpr (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hR t).1).toLp _

theorem asepFiniteRangeMarkedWeightedCompletedBracketL1Cauchy (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u)) (t:NNReal):
    CauchySeq (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  obtain ⟨e,he,N,HN⟩:=actualPalmMarkedArrowYoungTail A u q hU (ε/((t:ℝ)+1)) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm]
  unfold asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector
  rw [←MemLp.toLp_sub,actualPalmRealLpOneIntegral]
  have H:=asepFiniteRangeMarkedWeightedCorrectedBracketDifferenceL1 D hD ρ hρ hρ1 p hp hpos k (V m) (V n) (g m) (g n) (hg m) (hg n) (hR m) (hR n) t t le_rfl e he
  apply H.trans_lt
  change (t:ℝ)*(e*(‖A+q m‖^2+‖A+q n‖^2)+e⁻¹*‖q m-q n‖^2)<ε
  have hB:=HN m hm n hn
  have hD:0<(t:ℝ)+1:=by positivity
  have h1: (e*(‖A+q m‖^2+‖A+q n‖^2)+e⁻¹*‖q m-q n‖^2)*((t:ℝ)+1)<ε:=(lt_div_iff₀ hD).mp hB
  have h2:0≤e*(‖A+q m‖^2+‖A+q n‖^2)+e⁻¹*‖q m-q n‖^2:=by positivity
  nlinarith

theorem asepFiniteRangeMarkedWeightedCompletedBracketL1Limit (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (r:ℕ→ℕ) (hr:StrictMono r) (t:NNReal)
    (hAE:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V (r n)) (g (r n)) t a) atTop
        (𝓝 (asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r t a))):
    ∃hB:MemLp (asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r t) 1 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracketL1Vector D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t)
        atTop (𝓝 (hB.toLp _)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let F:=fun n=>asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k (V n) (g n) t
  let B:=asepFiniteRangeMarkedWeightedCompletedCorrectedBracket D ρ p k V g r t
  let hF:∀n,MemLp (F n) 1 μ:=fun n=>memLp_one_iff_integrable.mpr (asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k (V n) (g n) (hg n) (hR n) t).1
  haveI:Fact (1≤(1:ℝ≥0∞)):=⟨le_rfl⟩
  obtain ⟨M,hM⟩:=cauchySeq_tendsto_of_complete (asepFiniteRangeMarkedWeightedCompletedBracketL1Cauchy D hD ρ hρ hρ1 p hp hpos k V g hg hR u hU t)
  have hEq:=actualPalmL1PointwiseLimitAE μ (fun n=>F (r n)) (fun n=>hF (r n)) B M (hM.comp hr.tendsto_atTop) hAE
  have hB:MemLp B 1 μ:=(Lp.memLp M).ae_eq hEq.symm
  refine ⟨hB,?_⟩
  have hE:hB.toLp B=M:=(MemLp.toLp_congr hB (Lp.memLp M) hEq).trans (Lp.toLp_coeFn M (Lp.memLp M))
  change Tendsto _ atTop (𝓝 (hB.toLp B))
  rw [hE]
  exact hM
#print axioms asepFiniteRangeMarkedWeightedCompletedBracketL1Cauchy
#print axioms asepFiniteRangeMarkedWeightedCompletedBracketL1Limit
end
end ASEPTwoPin
