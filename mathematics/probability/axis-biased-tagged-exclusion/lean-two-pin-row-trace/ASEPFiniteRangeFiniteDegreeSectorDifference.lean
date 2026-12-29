import ASEPFiniteRangeBoundedDegreeDualToL2
import ASEPFiniteRangeActualSectorGraphPairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeSectorActualDifferencePairing (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r t:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i) (ht:∀i,0≤t i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i) (htpos:0<∑i∈D,t i)
    (hD':∀z∈D.image (fun z=>-z),z≠0)
    (hqpos':0<∑i∈D.image (fun z=>-z),q (-i)) (hrpos':0<∑i∈D.image (fun z=>-z),r (-i))
    (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (htpos':0<∑i∈D.image (fun z=>-z),t (-i))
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
    (hRate:p=fun z=>t z+(q z-r z))
    (a:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure)
    (c:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (hc:c.1.1=a.1.1)
    (g:asepFiniteRangeCommonCylinderCore):
    inner ℂ (c.1.2-a.1.2) g.1 =
    inner ℂ (B (S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos a))).1
      (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  let P:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos'
  let Q:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos'
  let R:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos'
  let T:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>t (-z)) (fun z=>ht _) htpos'
  have hP:P g=T g+(Q g-R g):=by
    simpa using asepFiniteRangeActualCylinderRateInterpolation ρ hρ hρ1 _ hD' _ _ _ _
      (fun z=>ht _) (fun z=>hq _) (fun z=>hr _) (fun z=>hp _) htpos' hqpos' hrpos' hpos' 1
      (by funext z;rw [hRate];ring) g
  let x:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' g
  let y:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>t (-z)) (fun z=>ht _) htpos' g
  have hx:=asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD p x.1 c.1 x.2 c.2
  have hy:=asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD t y.1 a.1 y.2 a.2
  have hx':inner ℂ g.1 c.1.2=inner ℂ (P g) c.1.1:=by
    change inner ℂ x.1.1 c.1.2=inner ℂ x.1.2 c.1.1 at hx
    rw [show x.1.1=g.1 from asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 _ hD' _ _ hpos' g] at hx
    exact hx
  have hy':inner ℂ g.1 a.1.2=inner ℂ (T g) a.1.1:=by
    change inner ℂ y.1.1 a.1.2=inner ℂ y.1.2 a.1.1 at hy
    rw [show y.1.1=g.1 from asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 _ hD' _ _ htpos' g] at hy
    exact hy
  have H:=asepFiniteRangeActualSectorGraphPairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' S hS B hB a g
  change _=inner ℂ a.1.1 (Q g-R g) at H
  rw [H,inner_sub_left]
  have hx'':inner ℂ c.1.2 g.1=inner ℂ c.1.1 (P g):=by
    calc
      _=star (inner ℂ g.1 c.1.2):=(inner_conj_symm (𝕜:=ℂ) _ _).symm
      _=star (inner ℂ (P g) c.1.1):=congrArg star hx'
      _=_:=inner_conj_symm (𝕜:=ℂ) _ _
  have hy'':inner ℂ a.1.2 g.1=inner ℂ a.1.1 (T g):=by
    calc
      _=star (inner ℂ g.1 a.1.2):=(inner_conj_symm (𝕜:=ℂ) _ _).symm
      _=star (inner ℂ (T g) a.1.1):=congrArg star hy'
      _=_:=inner_conj_symm (𝕜:=ℂ) _ _
  rw [hx'',hy'',hc,hP,inner_add_right]
  ring

#print axioms asepFiniteRangeSectorActualDifferencePairing
end
end ASEPTwoPin
