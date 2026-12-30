import ASEP1DWeakEndpointInitialDual
import ASEP1DActualRankWeakEndpointL2General
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankWeakEndpoint_initialDualBound_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp,
      Tendsto (fun T:NNReal=>‖χ T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0)∧
      ∀T:NNReal,∀g:LineL2 ρ hρ hρ1,
        |linePairTimeIntegral true S hS0 ρ hρ hρ1 p hp hpos g T
          (lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))|≤‖g‖*‖χ T‖:=by
  obtain ⟨lam,hlam,hlam0,u,d,χ,hmass,hG,hd,hχ,hL2⟩:=actualRankWeakEndpoint_L2Sublinear_general ρ hρ hρ1 S p hp δ hδ hControl hS0 hsym L hL hZ hpos hm
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  refine ⟨χ true,hL2,?_⟩
  intro T g
  have hv:Tendsto (fun n=>lam n•u n-b) atTop (𝓝 (-b)):=by simpa using hmass.sub (tendsto_const_nhds (x:=b))
  have HE:=lineWeakEndpoint_initialDual true S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ T u (fun n=>lam n•u n-b) (-b) (χ true T) hG hv (hχ true T) g
  rw [map_neg] at HE
  change |linePairTimeIntegral true S hS0 ρ hρ hρ1 p hp hpos g T b|≤_
  rw [←abs_neg,HE]
  exact (abs_real_inner_le_norm _ _).trans (by rw [LinearIsometry.norm_map])
#print axioms actualRankWeakEndpoint_initialDualBound_general
end
end ASEP1D
