import ASEPFiniteRangeActualFullDualTransportGradient
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualSectorGraphPairing (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r t:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i) (ht:∀i,0≤t i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i) (htpos:0<∑i∈D,t i)
    (hD':∀z∈D.image (fun z=>-z),z≠0)
    (hqpos':0<∑i∈D.image (fun z=>-z),q (-i)) (hrpos':0<∑i∈D.image (fun z=>-z),r (-i))
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)
    (B:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hB:∀u v:asepFiniteRangeCommonCylinderCore,
      inner ℂ (B (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos u)).1
        (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v)=
      inner ℂ ((asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos-
        asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos) u) v.1)
    (a:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure) (g:asepFiniteRangeCommonCylinderCore):
    let U:=asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos
    let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
    let L:=(asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos'-
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos')
    inner ℂ (B (S (U a))).1 (G g)=inner ℂ a.1.1 (L g):=by
  intro U G L
  let V:=asepFiniteRangeCylinderGraph ρ D t
  let A:=asepFiniteRangeArrowGradientGraphCLM ρ hρ hρ1 D hD t ht htpos
  let T:=A.codRestrict (asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos)
    (fun a=>asepFiniteRangeTrueEnergyHilbertMem ρ hρ hρ1 D hD t ht htpos a.1 a.2)
  have hcl:a.1∈closure (V:Set _):=a.2
  have hApprox:∀n:ℕ,∃q∈V,dist a.1 q<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose v hv hdist using hApprox
  have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hvT:Tendsto v atTop (𝓝 a.1):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h:=hinv (Iio_mem_nhds hε)
    filter_upwards [h] with n hn
    exact (dist_comm a.1 (v n) ▸ hdist n).trans hn
  let X(n:ℕ):V.topologicalClosure:=⟨v n,V.le_topologicalClosure (hv n)⟩
  have hXT:Tendsto X atTop (𝓝 a):=tendsto_subtype_rng.mpr hvT
  have hL:Tendsto (fun n=>inner ℂ (B (S (T (X n)))).1 (G g)) atTop (𝓝 (inner ℂ (B (S (T a))).1 (G g))):=
    (((continuous_subtype_val.comp (B.continuous.comp (S.continuous.comp T.continuous))).tendsto a).comp hXT).inner tendsto_const_nhds
  have hR:Tendsto (fun n=>inner ℂ (v n).1 (L g)) atTop (𝓝 (inner ℂ a.1.1 (L g))):=
    ((continuous_fst.tendsto a.1).comp hvT).inner tendsto_const_nhds
  have he:∀n,inner ℂ (B (S (T (X n)))).1 (G g)=inner ℂ (v n).1 (L g):=by
    intro n
    obtain ⟨f,hf⟩:=asepFiniteRangeCommonCylinderGraphLiftOntoCore ρ hρ hρ1 D hD t ht htpos (v n) (hv n)
    have h1:f.1=(v n).1:=by rw [←hf,asepFiniteRangeCommonCylinderGraphLiftFirst]
    have h2:asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD t ht htpos f=X n:=Subtype.ext hf
    rw [←h2,←h1]
    change inner ℂ (B (S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos f))).1 (G g)=_
    rw [hS]
    unfold G
    rw [hB]
    unfold L
    simp only [LinearMap.sub_apply,inner_sub_left,inner_sub_right]
    have hqA:=asepFiniteRangeCommonCylinderAdjoint ρ hρ hρ1 D hD q hq hqpos hD' hqpos' g f
    have hrA:=asepFiniteRangeCommonCylinderAdjoint ρ hρ hρ1 D hD r hr hrpos hD' hrpos' g f
    congr 1
    · calc
        _=star (inner ℂ g.1 (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos f)):=(inner_conj_symm (𝕜:=ℂ) _ _).symm
        _=star (inner ℂ (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos' g) f.1):=congrArg star hqA
        _=_:=inner_conj_symm (𝕜:=ℂ) _ _
    · calc
        _=star (inner ℂ g.1 (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos f)):=(inner_conj_symm (𝕜:=ℂ) _ _).symm
        _=star (inner ℂ (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos' g) f.1):=congrArg star hrA
        _=_:=inner_conj_symm (𝕜:=ℂ) _ _
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall he)) hR

#print axioms asepFiniteRangeActualSectorGraphPairing
end
end ASEPTwoPin
