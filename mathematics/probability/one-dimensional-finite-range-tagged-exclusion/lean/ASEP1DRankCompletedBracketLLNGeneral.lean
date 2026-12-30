import ASEP1DRankCompletedBracketLLN
import ASEP1DLineStationaryCylinderL1LLNGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCompletedBracket_scaledLLN_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ) (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (hQ:Tendsto (fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 (by omega) hZ (F n) (hR n).2) atTop (𝓝 Q))
    (B:NNReal→ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hB:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t,B t a=lineL1TimeIntegral true S Q t a)
    (ε:ℝ) (hε:0<ε):
    Tendsto (fun T:NNReal=>(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε*(T:ℝ)< |B t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|}) atTop (𝓝 0):=by
  let A:=fun n=>rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp (R n) L (hR n).1 (by omega) hZ (F n) (hR n).2
  let G:=fun n=>rankCorrectedLineCylinder S hS p hp (R n) L (hR n).1 (by omega) hZ (F n) (hR n).2
  have hApprox:∀d:ℝ,0<d→∃G:LineCylinderSpace,(∫η,|G.1 η-Q η|∂palmMeasure ρ hρ hρ1)<d:=by
    intro d hd
    have H:=Metric.tendsto_nhds.mp hQ d hd
    obtain ⟨n,hn⟩:=eventually_atTop.mp H
    refine ⟨G n,?_⟩
    rw [←rankCorrectedCoefficientL1_distance S hS ρ hρ hρ1 p hp (R n) L (hR n).1 (by omega) hZ (F n) (hR n).2 Q]
    have hN:=hn n le_rfl
    rw [dist_eq_norm] at hN
    exact hN
  have H:=lineStationaryL1_scaledMax_general ρ hρ hρ1 S hS hsym p hp hpos L hL hZ hPerm Q
    (Lp.stronglyMeasurable Q).measurable (memLp_one_iff_integrable.mp (Lp.memLp Q)) hApprox ε hε
  convert H using 1
  funext T
  apply measure_congr
  filter_upwards [hB] with a ha
  apply propext
  change (∃t:NNReal,t≤T∧ε*(T:ℝ)< |B t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|)↔(∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineL1TimeIntegral true S Q t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|)
  simp only [ha]
#print axioms rankCompletedBracket_scaledLLN_general
end
end ASEP1D
