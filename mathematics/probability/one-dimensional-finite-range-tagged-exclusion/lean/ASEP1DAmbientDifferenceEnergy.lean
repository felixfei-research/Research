import ASEP1DAmbientMarkedClosedForm
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem orderGraph_shiftDifferenceEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (k:ℤ) (u v:LineL2 ρ hρ hρ1)
    (ha:(u,v)∈(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure):
    -inner ℝ (orderRerootHilbert ρ hρ hρ1 k u-u) (orderRerootHilbert ρ hρ hρ1 k v-v)≤4*(-inner ℝ u v):=by
  let T:=orderRerootHilbert ρ hρ hρ1 k
  let G:=(lineGeneratorGraph false S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure
  have hT:(T u,T v)∈G:=orderGraph_closedShift ρ hρ hρ1 S hS p hp L hL hZ k (u,v) ha
  have hsum:(T u+u,T v+v)∈G:=G.add_mem hT ha
  have h:=lineClosedGraph_dissipative false S hS ρ hρ hρ1 p hp hpos L hL hZ _ hsum
  change inner ℝ (T u+u) (T v+v)≤0 at h
  rw [inner_add_left,inner_add_right,inner_add_right,T.inner_map_map] at h
  change -inner ℝ (T u-u) (T v-v)≤_
  rw [inner_sub_left,inner_sub_right,inner_sub_right,T.inner_map_map]
  linarith
theorem orderGraph_shiftDifferenceNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ) (u:LineL2 ρ hρ hρ1):
    ‖orderRerootHilbert ρ hρ hρ1 k u-u‖≤2*‖u‖:=by
  apply (norm_sub_le _ _).trans
  rw [LinearIsometry.norm_map,two_mul]
#print axioms orderGraph_shiftDifferenceEnergy
#print axioms orderGraph_shiftDifferenceNorm
end
end ASEP1D
