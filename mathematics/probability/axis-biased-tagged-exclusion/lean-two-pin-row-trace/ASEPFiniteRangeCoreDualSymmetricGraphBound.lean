import ASEPFiniteRangeCloudDualScaledModulus
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeCoreGradientSymmetricNorm (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (g:asepFiniteRangeCommonCylinderCore):
    let s:=asepFiniteRangeSymmetricRate p
    let hs:=asepFiniteRangeSymmetricRateNonneg p hp
    let hspos:0<∑i∈D,s i:=by rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos
    ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD s hs hspos g‖=
      ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  intro s hs hspos
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [asepFiniteRangeCommonCylinderGradientEnergy,asepFiniteRangeCommonCylinderGradientEnergy]
  let x:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos g
  let y:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD s hs hspos g
  obtain ⟨V,hV⟩:=g.2
  let gg:Finset Site→ℂ:=g.1
  have hX:x.1=(actualPalmCylinderLp V gg hV,asepFiniteRangeCylinderGeneratorLp ρ D p V gg hV):=by
    apply Prod.ext
    · rw [show x.1.1=g.1 from asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD p hp hpos g]
      rfl
    · exact asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD p hp hpos g V hV
  have hY:y.1=(actualPalmCylinderLp V gg hV,asepFiniteRangeCylinderGeneratorLp ρ D s V gg hV):=by
    apply Prod.ext
    · rw [show y.1.1=g.1 from asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 D hD s hs hspos g]
      rfl
    · exact asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD s hs hspos g V hV
  change 2*actualPalmGraphEnergy y.1=2*actualPalmGraphEnergy x.1
  rw [hY,hX,asepFiniteRangeCylinderSymmetricEnergy D hD hSym ρ p V gg hV]

theorem asepFiniteRangeCoreDualSymmetricGraphBound (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (C:ℝ) (hC:0≤C)
    (hDual:∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ f g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure):
    ‖inner ℂ a.1 f‖^2≤2*C^2*actualPalmGraphEnergy a:=by
  let s:=asepFiniteRangeSymmetricRate p
  have hs:∀i,0≤s i:=asepFiniteRangeSymmetricRateNonneg p hp
  have hspos:0<∑i∈D,s i:=by unfold s;rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos
  obtain ⟨b,hb,hpair⟩:=asepFiniteRangeActualL2SourceRiesz ρ hρ hρ1 D hD s hs hspos f C hC (by
    intro g
    rw [asepFiniteRangeCoreGradientSymmetricNorm D hD hSym ρ hρ hρ1 p hp hpos g]
    exact hDual g)
  let A:(asepFiniteRangeCylinderGraph ρ D s).topologicalClosure:=⟨a,ha⟩
  let J:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD s hs hspos
  have H:=asepFiniteRangeActualEnergyDualGraphExtension ρ hρ hρ1 D hD s hs hspos f b.1 hpair A
  change inner ℂ f a.1=inner ℂ b.1 (J A) at H
  have hN:‖inner ℂ a.1 f‖≤C*‖J A‖:=by
    rw [norm_inner_symm,H]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hN2:‖inner ℂ a.1 f‖^2≤(C*‖J A‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hN
  have hJ:‖J A‖^2=2*actualPalmGraphEnergy a:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD s hs hspos a ha
  rw [mul_pow,hJ] at hN2
  nlinarith only [hN2]

#print axioms asepFiniteRangeCoreGradientSymmetricNorm
#print axioms asepFiniteRangeCoreDualSymmetricGraphBound
end
end ASEPTwoPin
