import ASEPFiniteRangeActualDualSourcesDense
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCommonCylinderDense : DenseRange asepFiniteRangeCommonCylinderCore.subtype:=by
  intro f
  let A:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation f S
  have hA:Tendsto A atTop (𝓝 f):=lp.hasSum_single (by norm_num) f
  apply isClosed_closure.mem_of_tendsto hA
  apply Eventually.of_forall
  intro S
  apply subset_closure
  exact ⟨⟨A S,⟨S.biUnion id,actualHomogeneousTruncationCylinderSupport f S⟩⟩,rfl⟩

theorem asepFiniteRangeActualDualSourceUnique (f h:GlobalCloudL2)
    (he:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ f g.1=inner ℂ h g.1):f=h:=by
  have hclosed:IsClosed {v:GlobalCloudL2|inner ℂ (f-h) v=0}:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hd:=asepFiniteRangeCommonCylinderDense (f-h)
  have H:(f-h)∈{v:GlobalCloudL2|inner ℂ (f-h) v=0}:=closure_minimal (by
    rintro _ ⟨g,rfl⟩
    change inner ℂ (f-h) g.1=0
    rw [inner_sub_left,he,sub_self]) hclosed hd
  exact sub_eq_zero.mp (inner_self_eq_zero.mp H)

def asepFiniteRangeActualDualSourceCore (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    Submodule ℂ (asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos) where
  carrier:={b|∃f:GlobalCloudL2,∀g:asepFiniteRangeCommonCylinderCore,
      inner ℂ f g.1=inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)}
  zero_mem':=⟨0,by simp⟩
  add_mem':=by
    rintro b c ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,fun u=>?_⟩
    change inner ℂ (f+g) u.1=inner ℂ (b.1+c.1) _
    rw [inner_add_left,hf,hg,inner_add_left]
  smul_mem':=by
    rintro a b ⟨f,hf⟩
    refine ⟨a • f,fun u=>?_⟩
    change inner ℂ (a • f) u.1=inner ℂ (a • b.1) _
    rw [inner_smul_left,hf,inner_smul_left]

def asepFiniteRangeActualDualSourceMap (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    asepFiniteRangeActualDualSourceCore ρ hρ hρ1 D hD p hp hpos→ₗ[ℂ] GlobalCloudL2 where
  toFun b:=b.2.choose
  map_add' b c:=by
    apply asepFiniteRangeActualDualSourceUnique
    intro g
    have hb:=b.2.choose_spec g
    have hc:=c.2.choose_spec g
    have hbc:=(b+c).2.choose_spec g
    change inner ℂ (b+c).2.choose g.1=inner ℂ (b.2.choose+c.2.choose) g.1
    rw [hbc,inner_add_left,hb,hc]
    change inner ℂ (b.1.1+c.1.1) _=_
    rw [inner_add_left]
  map_smul' a b:=by
    apply asepFiniteRangeActualDualSourceUnique
    intro g
    have hb:=b.2.choose_spec g
    have hab:=(a • b).2.choose_spec g
    change inner ℂ (a • b).2.choose g.1=inner ℂ (a • b.2.choose) g.1
    rw [hab,inner_smul_left,hb]
    change inner ℂ (a • b.1.1) _=_
    rw [inner_smul_left]

#print axioms asepFiniteRangeCommonCylinderDense
#print axioms asepFiniteRangeActualDualSourceUnique
#print axioms asepFiniteRangeActualDualSourceMap
end
end ASEPTwoPin
