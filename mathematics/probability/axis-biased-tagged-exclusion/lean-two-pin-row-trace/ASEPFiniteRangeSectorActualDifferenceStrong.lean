import ASEPFiniteRangeBoundedDegreeDualSeqStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeSectorActualDifferenceStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    ∃v:GlobalCloudL2,Tendsto (fun n=>(c n).1.2-(a n).1.2) atTop (𝓝 v) ∧ actualDegreeAtMost m v ∧
      ∀g:asepFiniteRangeCommonCylinderCore,inner ℂ v g.1=
        inner ℂ (B (S u)).1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  let F:=fun n=>(c n).1.2-(a n).1.2
  let b:=fun n=>(B (S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n)))).1
  have hb:Tendsto b atTop (𝓝 (B (S u)).1):=(continuous_subtype_val.tendsto _).comp ((B.continuous.tendsto _).comp ((S.continuous.tendsto _).comp hu))
  have hf:∀n,actualDegreeAtMost m (F n):=by
    intro n W hW
    change (c n).1.2 W-(a n).1.2 W=0
    rw [ha2 n W hW,hc2 n W hW,sub_self]
  have he:∀n,∀g:asepFiniteRangeCommonCylinderCore,inner ℂ (F n) g.1=
      inner ℂ (b n) (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
    intro n g
    exact asepFiniteRangeSectorActualDifferencePairing ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' hpos' htpos' S hS B hB hRate (a n) (c n) (hc n) g
  exact asepFiniteRangeBoundedDegreeDualSeqStrong ρ hρ hρ1 D hD p hp hpos m F hf b (B (S u)).1 hb he

#print axioms asepFiniteRangeSectorActualDifferenceStrong
end
end ASEPTwoPin
