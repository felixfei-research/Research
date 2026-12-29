import ASEPFiniteRangeTrueEnergyComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeTrueEnergyEquiv (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p q:Site→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈E,q i)
    (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (hcomp:∀f:asepFiniteRangeCommonCylinderCore,
      actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 E hE q hq hqpos f).1≤
      C^2*actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1)
    (hcomp':∀f:asepFiniteRangeCommonCylinderCore,
      actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1≤
      K^2*actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 E hE q hq hqpos f).1):
    let P:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
    let Q:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 E hE q hq hqpos
    ∃S:P≃L[ℂ] Q,∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos f:=by
  intro P Q
  obtain ⟨A,hA⟩:=asepFiniteRangeTrueEnergyComparisonFactor ρ hρ hρ1 D E hD hE p q hp hq hpos hqpos C hC hcomp
  obtain ⟨B,hB⟩:=asepFiniteRangeTrueEnergyComparisonFactor ρ hρ hρ1 E D hE hD q p hq hp hqpos hpos K hK hcomp'
  have hBA:∀x:P,B (A x)=x:=by
    intro x
    have hd:=asepFiniteRangeCommonCylinderEnergyLiftDense ρ hρ hρ1 D hD p hp hpos x
    have hclosed:IsClosed {x:P|B (A x)=x}:=isClosed_eq (B.continuous.comp A.continuous) continuous_id
    apply (closure_minimal _ hclosed) hd
    rintro _ ⟨f,rfl⟩
    change B (A (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f))=_
    rw [hA,hB]
  have hAB:∀x:Q,A (B x)=x:=by
    intro x
    have hd:=asepFiniteRangeCommonCylinderEnergyLiftDense ρ hρ hρ1 E hE q hq hqpos x
    have hclosed:IsClosed {x:Q|A (B x)=x}:=isClosed_eq (A.continuous.comp B.continuous) continuous_id
    apply (closure_minimal _ hclosed) hd
    rintro _ ⟨f,rfl⟩
    change A (B (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos f))=_
    rw [hB,hA]
  let S:P≃L[ℂ] Q:={
    toLinearEquiv:={toLinearMap:=A.toLinearMap,invFun:=B,left_inv:=hBA,right_inv:=hAB}
    continuous_toFun:=A.continuous
    continuous_invFun:=B.continuous}
  exact ⟨S,hA⟩

#print axioms asepFiniteRangeTrueEnergyEquiv
end
end ASEPTwoPin
