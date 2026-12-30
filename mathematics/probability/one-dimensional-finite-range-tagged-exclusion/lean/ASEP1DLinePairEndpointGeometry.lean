import ASEP1DLinePairCylinderMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def lineEndpointNorm (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (f:LineL2 ρ hρ hρ1) (t:NNReal):ℝ:=
  ‖lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t f-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 f‖
theorem lineEndpointNorm_sq (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (f:LineL2 ρ hρ hρ1) (t:NNReal):
    (lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos f t)^2=2*‖f‖^2-2*inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos t f):=by
  unfold lineEndpointNorm linePairOperator
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  change ‖Q f-P f‖^2=_
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,P.inner_map_map,Q.inner_map_map,
    real_inner_self_eq_norm_sq,pullbackPairOperator_pair,real_inner_comm (Q f) (P f)]
  ring
theorem lineEndpointNorm_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (f:LineL2 ρ hρ hρ1) (t:NNReal):
    lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos f t≤2*‖f‖:=by
  unfold lineEndpointNorm
  apply (norm_sub_le _ _).trans
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,two_mul]
theorem linePairEndpoint_crossBound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (f g:LineL2 ρ hρ hρ1) (t:NNReal):
    |inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos t g)-inner ℝ f g|≤
      lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos f t*‖g‖:=by
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  unfold linePairOperator lineEndpointNorm
  change |inner ℝ f (pullbackPairOperator P Q g)-inner ℝ f g|≤‖Q f-P f‖*‖g‖
  rw [pullbackPairOperator_pair,←Q.inner_map_map f g,←inner_sub_left,←Q.norm_map g,norm_sub_rev (Q f) (P f)]
  exact abs_real_inner_le_norm _ _
#print axioms lineEndpointNorm_sq
#print axioms lineEndpointNorm_bound
#print axioms linePairEndpoint_crossBound
end
end ASEP1D
