import ASEPFiniteRangeCoreDualRepresentativeLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualRealSymmetric (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (C:ℝ) (hC:0≤C)
    (hDual:∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ f g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure):
    ‖inner ℂ a.1 (actualPalmRealLp f)‖^2≤(2*C)^2*actualPalmGraphEnergy a:=by
  let s:=asepFiniteRangeSymmetricRate p
  have hs:∀i,0≤s i:=asepFiniteRangeSymmetricRateNonneg p hp
  have hspos:0<∑i∈D,s i:=by unfold s;rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos
  have H:=asepFiniteRangeRealGraphDualBound D hD ρ hρ hρ1 s hs hspos f (Real.sqrt 2*C) (by
    intro b hb
    have K:=asepFiniteRangeCoreDualSymmetricGraphBound D hD hSym ρ hρ hρ1 p hp hpos f C hC hDual b hb
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact K) a ha
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at H
  nlinarith only [H]

#print axioms asepFiniteRangeCoreDualRealSymmetric
end
end ASEPTwoPin
