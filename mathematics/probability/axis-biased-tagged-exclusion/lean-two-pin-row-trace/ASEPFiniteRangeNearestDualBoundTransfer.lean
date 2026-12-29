import ASEPFiniteRangeNearestArrowCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeNearestDualBoundTransfer (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (q:Fin 4→ℝ) (D:Finset Site)
    (hp:∀i,0≤p i) (hD:∀z∈D,z≠0) (hpos:0<∑i∈D,p i)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (f:GlobalCloudL2) (b:ASEPFiniteRangeArrowL2 D)
    (hdual:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ f g.1=
      inner ℂ b (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ q).topologicalClosure):
    ‖inner ℂ a.1 f‖≤(2*‖b‖)*Real.sqrt (actualPalmGraphEnergy a):=by
  let A:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨a,hEq ha⟩
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  have h:=asepFiniteRangeActualEnergyDualGraphExtension ρ hρ hρ1 D hD p hp hpos f b hdual A
  change inner ℂ f a.1=inner ℂ b (G A) at h
  have he:0≤actualPalmGraphEnergy a:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos a (hEq ha))
  have hG:‖G A‖≤2*Real.sqrt (actualPalmGraphEnergy a):=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have h':‖G A‖^2=2*actualPalmGraphEnergy a:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos a (hEq ha)
    rw [h',mul_pow,Real.sq_sqrt he]
    linarith
  calc
    ‖inner ℂ a.1 f‖=‖inner ℂ f a.1‖:=by rw [norm_inner_symm]
    _=‖inner ℂ b (G A)‖:=congrArg norm h
    _≤‖b‖*‖G A‖:=norm_inner_le_norm _ _
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hG (norm_nonneg b)]

#print axioms asepFiniteRangeNearestDualBoundTransfer
end
end ASEPTwoPin
