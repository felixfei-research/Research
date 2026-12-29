import ASEPFiniteRangeActualCylinderRateInterpolation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualResolventIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (htpos':0<∑i∈D.image (fun z=>-z),t (-i))
    (δ:ℝ) (hRate:t=fun z=>p z+δ*(q z-r z)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (c:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos)
    (hsource:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ c.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g)=
      inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)):
    let U:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD t ht htpos hD' htpos' lam hlam
    let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    let x:GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=((U c).1,S (U c).2)
    x=A b+(δ:ℂ) • A (B x.2):=by
  intro U A x
  have h:x=A (b+(δ:ℂ) • B x.2):=by
    apply asepFiniteRangeActualFullDualUnique ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    · intro g
      let P:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos'
      let Q:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos'
      let R:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos'
      let T:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>t (-z)) (fun z=>ht _) htpos'
      have hT:T g=P g+(δ:ℂ) • (Q g-R g):=asepFiniteRangeActualCylinderRateInterpolation ρ hρ hρ1 _ hD' _ _ _ _
        (fun z=>hp _) (fun z=>hq _) (fun z=>hr _) (fun z=>ht _) hpos' hqpos' hrpos' htpos' δ
          (by funext z;rw [hRate]) g
      have h1:=asepFiniteRangeActualFullDualWeakEquation ρ hρ hρ1 D hD t ht htpos hD' htpos' lam hlam c g
      have h2:=asepFiniteRangeActualFullDualSectorPairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' S hS B hB htpos' lam hlam c g
      change inner ℂ (U c).1 ((lam:ℂ) • g.1-T g)=(Real.sqrt lam:ℂ)*inner ℂ c.1 _ at h1
      change inner ℂ (U c).1 (Q g-R g)=(Real.sqrt lam:ℂ)*inner ℂ (B x.2).1 _ at h2
      change inner ℂ (U c).1 ((lam:ℂ) • g.1-P g)=(Real.sqrt lam:ℂ)*inner ℂ (b.1+(δ:ℂ) • (B x.2).1) _
      rw [show (lam:ℂ) • g.1-P g=((lam:ℂ) • g.1-T g)+(δ:ℂ) • (Q g-R g) by rw [hT];abel,
        inner_add_right,inner_smul_right,h1,h2,hsource,inner_add_left,inner_smul_left,Complex.conj_ofReal]
      ring
    · intro e
      exact asepFiniteRangeActualFullDualTransportGradient ρ hρ hρ1 D D hD hD t p ht hp htpos hpos S hS hD' htpos' lam hlam c e
  calc
    x=A (b+(δ:ℂ) • B x.2):=h
    _=A b+(δ:ℂ) • A (B x.2):=by rw [map_add,map_smul]

#print axioms asepFiniteRangeActualFullDualResolventIdentity
end
end ASEPTwoPin
