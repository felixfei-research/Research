import ASEP1DActualRankVanishingMass
import ASEP1DWeakEndpointInitialDualGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankResolvent_vanishingMass_general {ι:Type*} (l:Filter ι) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0)
    (lam:ι→ℝ) (u:ι→LineL2 ρ hρ hρ1) (hlam:∀i,0<lam i) (hlam0:Tendsto lam l (𝓝 0))
    (hu:∀i,(u i,lam i•u i-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure):
    Tendsto (fun i=>Real.sqrt (lam i)*‖u i‖) l (𝓝 0):=by
  obtain ⟨χ,hχ,hB⟩:=actualRankWeakEndpoint_initialDualBound_general ρ hρ hρ1 S p hp δ hδ hControl hS0 hsym L hL hZ hpos hm
  exact lineResolvent_massLimit l S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ _ χ hχ hB lam u hlam hlam0 hu
#print axioms actualRankResolvent_vanishingMass_general
end
end ASEP1D
