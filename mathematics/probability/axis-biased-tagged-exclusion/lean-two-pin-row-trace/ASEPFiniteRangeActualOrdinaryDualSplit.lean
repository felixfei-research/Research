import ASEPFiniteRangeActualOrdinaryWeakEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualOrdinaryDualSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hRate:p=fun z=>t z+(q z-r z)) (lam:ℝ) (hlam:0<lam)
    (f g:GlobalCloudL2)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hb:∀u:asepFiniteRangeCommonCylinderCore,inner ℂ (f-g) u.1=
       inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u)):
    let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
    let c:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD t ht htpos lam hlam g
    let Gp:=asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos
    let Gt:=asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos
    let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    (((Real.sqrt lam:ℂ) • a.1.1),Gp a)=(((Real.sqrt lam:ℂ) • c.1.1),S (Gt c)) + A (b+B (S (Gt c))):=by
  intro a c Gp Gt A
  let x:GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=
    (((Real.sqrt lam:ℂ) • a.1.1),Gp a)-(((Real.sqrt lam:ℂ) • c.1.1),S (Gt c))
  have h:x=A (b+B (S (Gt c))):=by
    apply asepFiniteRangeActualFullDualUnique ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    · intro u
      let P:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos'
      let Q:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>q (-z)) (fun z=>hq _) hqpos'
      let R:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>r (-z)) (fun z=>hr _) hrpos'
      let T:=asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>t (-z)) (fun z=>ht _) htpos'
      have hP:P u=T u+(Q u-R u):=by
        simpa using asepFiniteRangeActualCylinderRateInterpolation ρ hρ hρ1 _ hD' _ _ _ _
          (fun z=>ht _) (fun z=>hq _) (fun z=>hr _) (fun z=>hp _) htpos' hqpos' hrpos' hpos' 1
          (by funext z;rw [hRate];ring) u
      have h1:=asepFiniteRangeActualOrdinaryWeakEquation ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam f u
      have h2:=asepFiniteRangeActualOrdinaryWeakEquation ρ hρ hρ1 D hD t ht htpos hD' htpos' lam hlam g u
      have h3:=asepFiniteRangeActualSectorGraphPairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' S hS B hB c u
      change inner ℂ a.1.1 ((lam:ℂ) • u.1-P u)=inner ℂ f u.1 at h1
      change inner ℂ c.1.1 ((lam:ℂ) • u.1-T u)=inner ℂ g u.1 at h2
      change inner ℂ (B (S (Gt c))).1 _=inner ℂ c.1.1 (Q u-R u) at h3
      change inner ℂ (((Real.sqrt lam:ℂ) • a.1.1)-((Real.sqrt lam:ℂ) • c.1.1)) ((lam:ℂ) • u.1-P u)=_
      rw [inner_sub_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,h1,
        show (lam:ℂ) • u.1-P u=((lam:ℂ) • u.1-T u)-(Q u-R u) by rw [hP];abel,
        inner_sub_right,h2,←h3]
      have hh:=hb u
      rw [inner_sub_left] at hh
      change _=(Real.sqrt lam:ℂ)*inner ℂ (b.1+(B (S (Gt c))).1) _
      rw [inner_add_left,←hh]
      ring
    · intro e
      change asepFiniteRangeArrowGradientCoeff ρ D p (((Real.sqrt lam:ℂ) • a.1.1)-((Real.sqrt lam:ℂ) • c.1.1)) e=
        (Real.sqrt lam:ℂ)*((Gp a).1-(S (Gt c)).1) e
      rw [asepFiniteRangeArrowGradientCoeffSub,asepFiniteRangeArrowGradientCoeffSmul,asepFiniteRangeArrowGradientCoeffSmul,
        ←asepFiniteRangeActualEnergyTransportGraph ρ hρ hρ1 D D hD hD t p ht hp htpos hpos S hS c e]
      change _=(Real.sqrt lam:ℂ)*((Gp a).1 e-(S (Gt c)).1 e)
      change (Real.sqrt lam:ℂ)*(Gp a).1 e-(Real.sqrt lam:ℂ)*(S (Gt c)).1 e=_
      ring
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

#print axioms asepFiniteRangeActualOrdinaryDualSplit
end
end ASEPTwoPin
