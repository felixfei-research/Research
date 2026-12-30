import ASEP1DAnchorWeightedClosedGradient
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineClosedGraph_zeroVertical (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (v:LineL2 ρ hρ hρ1)
    (hv:((0:LineL2 ρ hρ hρ1),v)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):v=0:=by
  let G:=(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure
  let V:=lineCylinderToLp ρ hρ hρ1
  let U:=lineGeneratorLinear m S hS p hp L hL hZ
  have hO:∀F:LineCylinderSpace,inner ℝ (V F) v=0:=by
    intro F
    have hF:(V F,V (U F))∈G:=Submodule.le_topologicalClosure _ ⟨F,rfl⟩
    have H(t:ℝ):(V F,V (U F)+t•v)∈G:=by
      have H:=G.add_mem hF (G.smul_mem t hv)
      simpa using H
    have Hineq(t:ℝ):inner ℝ (V F) (V (U F))+t*inner ℝ (V F) v≤0:=by
      have H':=lineClosedGraph_dissipative m S hS ρ hρ hρ1 p hp hpos L hL hZ _ (H t)
      change inner ℝ (V F) (V (U F)+t•v)≤0 at H'
      rwa [inner_add_right,real_inner_smul_right] at H'
    by_contra! he
    have H':=Hineq ((1-inner ℝ (V F) (V (U F)))/(inner ℝ (V F) v))
    rw [div_mul_cancel₀ _ he] at H'
    linarith
  obtain ⟨F,hF⟩:=lineGraphCylinderApproximation m S hS ρ hρ hρ1 p hp L hL hZ ((0:LineL2 ρ hρ hρ1),v) hv
  have hU:Tendsto (fun n=>V (U (F n))) atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp hF
  have H:Tendsto (fun n=>inner ℝ (V (U (F n))) v) atTop (𝓝 (inner ℝ v v)):=hU.inner tendsto_const_nhds
  have H0:Tendsto (fun n=>inner ℝ (V (U (F n))) v) atTop (𝓝 0):=tendsto_const_nhds.congr (fun n=>(hO _).symm)
  have e:=tendsto_nhds_unique H H0
  exact inner_self_eq_zero.mp e
theorem lineClosedGraph_singleValued (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (u v w:LineL2 ρ hρ hρ1)
    (hv:(u,v)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hw:(u,w)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):v=w:=by
  have H:((0:LineL2 ρ hρ hρ1),v-w)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=by
    have H:=(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure.sub_mem hv hw
    simpa using H
  exact sub_eq_zero.mp (lineClosedGraph_zeroVertical m S hS ρ hρ hρ1 p hp hpos L hL hZ _ H)
#print axioms lineClosedGraph_zeroVertical
#print axioms lineClosedGraph_singleValued
end
end ASEP1D
