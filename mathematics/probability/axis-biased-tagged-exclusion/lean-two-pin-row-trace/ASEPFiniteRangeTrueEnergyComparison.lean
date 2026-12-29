import ASEPFiniteRangeCylinderEnergyDense
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeCommonCylinderEnergyLift (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeCommonCylinderCore→ₗ[ℂ] asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=
  LinearMap.codRestrict _ (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos) (fun f=>
    asepFiniteRangeTrueEnergyHilbertMem ρ hρ hρ1 D hD p hp hpos _ (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).2)

theorem asepFiniteRangeCommonCylinderEnergyLiftDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    DenseRange (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos):=by
  intro x
  apply closure_subtype.mpr
  have he:Subtype.val '' Set.range (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos)=
    (LinearMap.range (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos):Set (ASEPFiniteRangeArrowL2 D)):=by
    ext y
    constructor
    · rintro ⟨z,⟨f,rfl⟩,rfl⟩
      exact ⟨f,rfl⟩
    · rintro ⟨f,rfl⟩
      exact ⟨_,⟨f,rfl⟩,rfl⟩
  rw [he,←Submodule.topologicalClosure_coe,asepFiniteRangeCommonCylinderEnergyDense ρ hρ hρ1 D hD p hp hpos]
  exact x.2

theorem asepFiniteRangeTrueEnergyComparisonFactor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p q:Site→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈E,q i)
    (C:ℝ) (hC:0≤C)
    (hcomp:∀f:asepFiniteRangeCommonCylinderCore,
      actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 E hE q hq hqpos f).1≤
      C^2*actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos f).1):
    let P:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
    let Q:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 E hE q hq hqpos
    ∃S:P→L[ℂ] Q,∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos f:=by
  intro P Q
  let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
  let T:=asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos
  haveI:CompleteSpace Q:=(Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hBound:∀f,‖T f‖≤C*‖G f‖:=by
    intro f
    change ‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 E hE q hq hqpos f‖≤C*‖G f‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow,asepFiniteRangeCommonCylinderGradientEnergy]
    unfold G
    rw [asepFiniteRangeCommonCylinderGradientEnergy]
    nlinarith only [hcomp f]
  obtain ⟨S,hS⟩:=actualLinearMapRangeBoundedFactor G T C hC hBound
  have he:(LinearMap.range G).topologicalClosure=P:=asepFiniteRangeCommonCylinderEnergyDense ρ hρ hρ1 D hD p hp hpos
  let j:P→ₗ[ℂ] (LinearMap.range G).topologicalClosure:=Submodule.inclusion (le_of_eq he.symm)
  let J:=j.mkContinuous 1 (fun x=>by change ‖x.1‖≤1*‖x.1‖;rw [one_mul])
  refine ⟨S.comp J,?_⟩
  intro f
  change S (J _) = T f
  have h:J (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)=
      ⟨G f,(LinearMap.range G).le_topologicalClosure ⟨f,rfl⟩⟩:=Subtype.ext rfl
  rw [h,hS]

#print axioms asepFiniteRangeCommonCylinderEnergyLiftDense
#print axioms asepFiniteRangeTrueEnergyComparisonFactor
end
end ASEPTwoPin
