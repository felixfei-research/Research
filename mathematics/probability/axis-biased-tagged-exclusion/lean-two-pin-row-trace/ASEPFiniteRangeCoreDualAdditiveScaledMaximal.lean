import ASEPFiniteRangeCoreDualRealSymmetric
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualAdditiveScaledMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (C:ℝ) (hC:0≤C)
    (hDual:∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ f g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (T:NNReal) (hT:0<T) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ)< |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a| }≤
      ENNReal.ofReal (256*C^2/ε^2):=by
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  have H:=asepFiniteRangeCloudEnergyDualAdditiveMaximal D hD hSym ρ hρ hρ1 p hp hpos (actualPalmRealLp f)
    (actualPalmRealLpIdempotent f) (2*C)
    (asepFiniteRangeCoreDualRealSymmetric D hD hSym ρ hρ hρ1 p hp hpos f C hC hDual) T (ε*Real.sqrt (T:ℝ)) (by positivity)
  simp_rw [asepFiniteRangeCloudEnvAdditiveRealProjection] at H
  apply H.trans_eq
  congr 1
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp
  ring

#print axioms asepFiniteRangeCoreDualAdditiveScaledMaximal
end
end ASEPTwoPin
