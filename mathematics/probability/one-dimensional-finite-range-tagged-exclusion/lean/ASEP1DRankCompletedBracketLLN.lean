import ASEP1DLineStationaryCylinderL1LLN
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem rankCorrectedCoefficientL1_distance (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1)):
    ‖rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF-Q‖=
      ∫η,|(rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF).1 η-Q η|∂palmMeasure ρ hρ hρ1:=by
  let A:=rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  have hA:∀ᵐη∂palmMeasure ρ hρ hρ1,A η=G.1 η:=by unfold A rankCorrectedCoefficientL1 G rankCorrectedLineCylinder;exact MemLp.coeFn_toLp _
  have H:=actualPalmRealLpOneIntegral (palmMeasure ρ hρ hρ1) (fun η=>(A-Q) η) (Lp.memLp (A-Q))
  rw [Lp.toLp_coeFn (A-Q) (Lp.memLp (A-Q))] at H
  change ‖A-Q‖=_
  rw [H]
  apply integral_congr_ae
  filter_upwards [hA,Lp.coeFn_sub A Q] with η ha hb
  rw [hb,Pi.sub_apply,ha]
theorem rankCompletedBracket_scaledLLN (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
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
  have H:=lineStationaryL1_scaledMax ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hmem hlow Q
    (Lp.stronglyMeasurable Q).measurable (memLp_one_iff_integrable.mp (Lp.memLp Q)) hApprox ε hε
  convert H using 1
  funext T
  apply measure_congr
  filter_upwards [hB] with a ha
  apply propext
  change (∃t:NNReal,t≤T∧ε*(T:ℝ)< |B t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|)↔(∃t:NNReal,t≤T∧ε*(T:ℝ)< |lineL1TimeIntegral true S Q t a-(t:ℝ)*(∫η,Q η∂palmMeasure ρ hρ hρ1)|)
  simp only [ha]
#print axioms rankCorrectedCoefficientL1_distance
#print axioms rankCompletedBracket_scaledLLN
end
end ASEP1D
