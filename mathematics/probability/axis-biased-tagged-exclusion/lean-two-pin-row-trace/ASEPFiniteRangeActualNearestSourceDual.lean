import ASEPFiniteRangeActualOrdinaryDualSplit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualNearestSourceDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ)
    (hEq:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure≤(actualPalmCylinderGraph ρ q).topologicalClosure)
    (K C:ℝ) (hK:0≤K) (hC:0≤C)
    (hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖≤
      K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (f:GlobalCloudL2)
    (hf:∀a:GlobalCloudL2×GlobalCloudL2, a∈(actualPalmCylinderGraph ρ q).topologicalClosure→
      ‖inner ℂ a.1 f‖≤C*Real.sqrt (actualPalmGraphEnergy a)):
    ∃b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,
       ∀g:asepFiniteRangeCommonCylinderCore, inner ℂ f g.1=
        inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  obtain ⟨b,_,hb⟩:=asepFiniteRangeActualL2SourceRiesz ρ hρ hρ1 D hD p hp hpos f (C*K) (mul_nonneg hC hK) (by
    intro g
    let a:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD t ht htpos g
    have he:a.1.1=g.1:=asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD t ht htpos g
    have h:=hf a.1 (hEq a.2)
    rw [he,norm_inner_symm] at h
    have hG:=asepFiniteRangeCommonCylinderGradientEnergy ρ hρ hρ1 D hD t ht htpos g
    have hE:0≤actualPalmGraphEnergy a.1:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD t ht htpos a.1 a.2)
    have hS:Real.sqrt (actualPalmGraphEnergy a.1)≤‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
      rw [Real.sq_sqrt hE,hG]
      change actualPalmGraphEnergy a.1≤2*actualPalmGraphEnergy a.1
      linarith
    calc
      _≤C*Real.sqrt (actualPalmGraphEnergy a.1):=h
      _≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖:=mul_le_mul_of_nonneg_left hS hC
      _≤C*(K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖):=mul_le_mul_of_nonneg_left (hcomp g) hC
      _=_:=by ring)
  exact ⟨b,hb⟩

#print axioms asepFiniteRangeActualNearestSourceDual
end
end ASEPTwoPin
