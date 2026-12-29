import ASEPFiniteRangeSectorActualDifferenceStrong
import ASEPFiniteRangeCoreDualRepresentativeLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeSectorActualDifferenceStrongDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (a:ℕ→(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure)
    (c:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hc:∀n,(c n).1.1=(a n).1.1) (m:ℕ)
    (ha2:∀n,actualDegreeAtMost m (a n).1.2) (hc2:∀n,actualDegreeAtMost m (c n).1.2)
    (u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos)
    (hu:Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n)) atTop (𝓝 u)):
    ∃v:GlobalCloudL2,Tendsto (fun n=>(c n).1.2-(a n).1.2) atTop (𝓝 v) ∧
      (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ v g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
      ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
        ‖inner ℂ ((c n).1.2-(a n).1.2-v) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  obtain ⟨v,hv,_,hpair⟩:=asepFiniteRangeSectorActualDifferenceStrong ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' hpos' htpos' S hS B hB hRate a c hc m ha2 hc2 u hu
  let b:=fun n=>B (S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n)))
  have hb:Tendsto b atTop (𝓝 (B (S u))):=(B.continuous.tendsto _).comp ((S.continuous.tendsto _).comp hu)
  refine ⟨v,hv,?_⟩
  apply asepFiniteRangeCoreDualRepresentativeLimit ρ hρ hρ1 D hD p hp hpos _ v b (B (S u)) hb _ hpair
  intro n g
  exact asepFiniteRangeSectorActualDifferencePairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' hpos' htpos' S hS B hB hRate (a n) (c n) (hc n) g

#print axioms asepFiniteRangeSectorActualDifferenceStrongDual
end
end ASEPTwoPin
