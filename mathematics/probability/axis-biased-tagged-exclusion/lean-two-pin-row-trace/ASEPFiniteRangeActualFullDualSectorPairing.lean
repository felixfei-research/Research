import ASEPFiniteRangeActualSectorGraphPairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualSectorPairing (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (htpos':0<∑i∈D.image (fun z=>-z),t (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos) (g:asepFiniteRangeCommonCylinderCore):
    let U:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD t ht htpos hD' htpos' lam hlam
    let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
    let L:=(asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos'-
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos')
    inner ℂ (U b).1 (L g)=(Real.sqrt lam:ℂ)*inner ℂ (B (S (U b).2)).1 (G g):=by
  intro U G L
  have hd:=asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD t ht htpos hD' htpos' b
  have hc:IsClosed {x|inner ℂ (U x).1 (L g)=(Real.sqrt lam:ℂ)*inner ℂ (B (S (U x).2)).1 (G g)}:=
    isClosed_eq ((continuous_fst.comp U.continuous).inner continuous_const)
      (continuous_const.mul ((continuous_subtype_val.comp (B.continuous.comp (S.continuous.comp (continuous_snd.comp U.continuous)))).inner continuous_const))
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  let f:=asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD t ht htpos u
  let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD t ht htpos lam hlam f
  change inner ℂ (U u.1).1 (L g)=(Real.sqrt lam:ℂ)*inner ℂ (B (S (U u.1).2)).1 (G g)
  unfold U
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]
  change inner ℂ ((Real.sqrt lam:ℂ) • a.1.1) (L g)=(Real.sqrt lam:ℂ)*
    inner ℂ (B (S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos a))).1 (G g)
  rw [inner_smul_left,Complex.conj_ofReal]
  exact congrArg (fun z=>(Real.sqrt lam:ℂ)*z)
    (asepFiniteRangeActualSectorGraphPairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' S hS B hB a g).symm

#print axioms asepFiniteRangeActualFullDualSectorPairing
end
end ASEPTwoPin
