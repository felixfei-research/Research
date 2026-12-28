import ASEPActualPalmSupL2Contraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmSupL2Range (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Submodule ℂ GlobalCloudL2:=
  LinearMap.range (actualPalmSupClosureL2Map ρ hρ hρ1).toLinearMap

def actualPalmSupL2RangeOf (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSupClosure):actualPalmSupL2Range ρ hρ hρ1:=
  ⟨actualPalmSupClosureL2Map ρ hρ hρ1 F,⟨F,rfl⟩⟩

def actualPalmHilbertRangeStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:actualPalmSupL2Range ρ hρ hρ1):actualPalmSupL2Range ρ hρ hρ1:=
  actualPalmSupL2RangeOf ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht f.property.choose)

theorem actualPalmHilbertRangeStepExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    actualPalmHilbertRangeStep ρ hρ hρ1 p hp t ht (actualPalmSupL2RangeOf ρ hρ hρ1 F)=
      actualPalmSupL2RangeOf ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F):=by
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let T:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht
  let G:=(actualPalmSupL2RangeOf ρ hρ hρ1 F).property.choose
  have hG:J G=J F:=(actualPalmSupL2RangeOf ρ hρ hρ1 F).property.choose_spec
  apply Subtype.ext
  change J (T G)=J (T F)
  have he:=actualPalmSupL2Contraction ρ hρ hρ1 p hp t ht (G-F)
  change ‖J (T (G-F))‖≤‖J (G-F)‖ at he
  rw [map_sub,map_sub,map_sub,hG,sub_self,norm_zero,norm_le_zero_iff,sub_eq_zero] at he
  exact he

def actualPalmHilbertRangeLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):actualPalmSupL2Range ρ hρ hρ1→ₗ[ℂ]actualPalmSupL2Range ρ hρ hρ1 where
  toFun:=actualPalmHilbertRangeStep ρ hρ hρ1 p hp t ht
  map_add':=by
    intro f g
    obtain ⟨F,hF⟩:=f.property
    obtain ⟨G,hG⟩:=g.property
    have ef:f=actualPalmSupL2RangeOf ρ hρ hρ1 F:=Subtype.ext hF.symm
    have eg:g=actualPalmSupL2RangeOf ρ hρ hρ1 G:=Subtype.ext hG.symm
    rw [ef,eg,←show actualPalmSupL2RangeOf ρ hρ hρ1 (F+G)=actualPalmSupL2RangeOf ρ hρ hρ1 F+actualPalmSupL2RangeOf ρ hρ hρ1 G by apply Subtype.ext;exact map_add _ _ _]
    simp only [actualPalmHilbertRangeStepExact,map_add]
    apply Subtype.ext
    exact map_add _ _ _
  map_smul':=by
    intro c f
    obtain ⟨F,hF⟩:=f.property
    have ef:f=actualPalmSupL2RangeOf ρ hρ hρ1 F:=Subtype.ext hF.symm
    rw [ef,←show actualPalmSupL2RangeOf ρ hρ hρ1 (c • F)=c • actualPalmSupL2RangeOf ρ hρ hρ1 F by apply Subtype.ext;exact map_smul _ _ _]
    simp only [actualPalmHilbertRangeStepExact,map_smul]
    apply Subtype.ext
    exact map_smul _ _ _

theorem actualPalmHilbertRangeStepContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:actualPalmSupL2Range ρ hρ hρ1):
    ‖actualPalmHilbertRangeStep ρ hρ hρ1 p hp t ht f‖≤‖f‖:=by
  obtain ⟨F,hF⟩:=f.property
  have ef:f=actualPalmSupL2RangeOf ρ hρ hρ1 F:=Subtype.ext hF.symm
  rw [ef,actualPalmHilbertRangeStepExact]
  exact actualPalmSupL2Contraction ρ hρ hρ1 p hp t ht F

#print axioms actualPalmHilbertRangeStepExact
#print axioms actualPalmHilbertRangeLinear
#print axioms actualPalmHilbertRangeStepContract
end
end ASEPTwoPin
