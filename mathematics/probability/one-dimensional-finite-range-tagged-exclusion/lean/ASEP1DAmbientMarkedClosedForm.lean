import ASEP1DAmbientMarkedHilbertForm
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineMarkedAmbient_closedHilbertEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (u v w:LineL2 ρ hρ hρ1)
    (hv:(u,v)∈(lineGeneratorGraph true S hS0 p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hw:(u,w)∈(lineGeneratorGraph false S hS0 p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    δ*(-2*inner ℝ u w)≤(2*δ+2*restoreEnergyConstant S p L)*(-2*inner ℝ u v):=by
  let V:=lineCylinderToLp ρ hρ hρ1
  let M:=lineGeneratorLinear true S hS0 p hp L hL hZ
  let U:=lineGeneratorLinear false S hS0 p hp L hL hZ
  let T:=orderRerootHilbert ρ hρ hρ1 (-1)
  let b:=V (rankDriftCylinderVector S hS0 p hp L hL hZ)
  let Q:=actualRankFluxToLp ρ hρ hρ1 S p
  obtain ⟨F,hF⟩:=lineGraphCylinderApproximation true S hS0 ρ hρ hρ1 p hp L hL hZ (u,v) hv
  have hV:Tendsto (fun n=>V (F n)) atTop (𝓝 u):=continuous_fst.continuousAt.tendsto.comp hF
  have hM:Tendsto (fun n=>V (M (F n))) atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp hF
  obtain ⟨J,hJ⟩:=cauchySeq_tendsto_of_complete (actualRankFlux_graphCauchy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ hpos F hV.cauchySeq hM.cauchySeq)
  have hT:Tendsto (fun n=>T (Q (F n))) atTop (𝓝 (T J)):=T.continuous.continuousAt.tendsto.comp hJ
  have hU:Tendsto (fun n=>V (U (F n))) atTop (𝓝 (b+v-(J-T J))):=by
    have H:∀n,V (U (F n))=b+V (M (F n))-(Q (F n)-T (Q (F n))):=by
      intro n
      have h:=rankFlux_cylinderHilbertDivergence ρ hρ hρ1 S p hp hS0 L hL hZ (F n)
      change b+(V (M (F n))-V (U (F n)))=Q (F n)-T (Q (F n)) at h
      rw [←h];abel
    simpa only [H] using (tendsto_const_nhds.add hM).sub (hJ.sub hT)
  have hW:(u,b+v-(J-T J))∈(lineGeneratorGraph false S hS0 p hp L hL hZ ρ hρ hρ1).topologicalClosure:=
    mem_closure_iff_seq_limit.mpr ⟨fun n=>(V (F n),V (U (F n))),fun n=>⟨F n,rfl⟩,hV.prodMk_nhds hU⟩
  have e:=lineClosedGraph_singleValued false S hS0 ρ hρ hρ1 p hp hpos L hL hZ u _ w hW hw
  rw [e] at hU
  have hL1:Tendsto (fun n=>δ*(-2*inner ℝ (V (F n)) (V (U (F n))))) atTop (𝓝 (δ*(-2*inner ℝ u w))):=tendsto_const_nhds.mul (tendsto_const_nhds.mul (hV.inner hU))
  have hL2:Tendsto (fun n=>(2*δ+2*restoreEnergyConstant S p L)*(-2*inner ℝ (V (F n)) (V (M (F n))))) atTop (𝓝 ((2*δ+2*restoreEnergyConstant S p L)*(-2*inner ℝ u v))):=tendsto_const_nhds.mul (tendsto_const_nhds.mul (hV.inner hM))
  exact le_of_tendsto_of_tendsto hL1 hL2 (Eventually.of_forall fun n=>lineMarkedAmbient_cylinderHilbertEnergy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ hpos (F n))
#print axioms lineMarkedAmbient_closedHilbertEnergy
end
end ASEP1D
