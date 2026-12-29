import ASEPFiniteRangeSectorActualDifferenceStrongDual
import ASEPFiniteRangeReferenceCorrectorResidualEquation
import ASEPFiniteRangeReferenceResidualGridDual
import ASEPFiniteRangeReferenceCorrectorEnergyStrong
import ASEPFiniteRangeCoreDualRepresentativeLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangePhysicalReferenceResidualStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (q0:Fin 4→ℝ) (hq0:∀i,0≤q0 i) (hq0pos:0<∑i:Fin 4,q0 i) (hx:0<q0 0+q0 1) (hy:0<q0 2+q0 3)
    (hEq:(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure=(actualPalmCylinderGraph ρ q0).topologicalClosure)
    (K:ℝ) (hK:0≤K)
    (hcomp:∀g:asepFiniteRangeCommonCylinderCore,‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD t ht htpos g‖≤
      K*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q0 i≠0)
    (b0:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hb0:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ (asepFiniteRangeDriftCloud ρ D p k-actualPalmTaggedDriftCloud ρ q0 k) g.1=
      inner ℂ b0.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)):
    let a:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q0 k n
    let f:=fun n=>asepFiniteRangeDriftCloud ρ D p k+(a n).1.2-(actualPalmCorrectorGridMass n:ℂ) • (a n).1.1
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,∃v:GlobalCloudL2,
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos (a n)) atTop (𝓝 u) ∧
      Tendsto f atTop (𝓝 v) ∧
      (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ v g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
      ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
        ‖inner ℂ (f n-v) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  intro a f
  let c:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 t ht htpos q0 k n
  let w:=asepFiniteRangeDriftCloud ρ D p k-actualPalmTaggedDriftCloud ρ q0 k
  let r0:=fun n=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 q0 hq0 hq0pos (actualPalmCorrectorGridMass n) k
  let s0:=fun n=>(a n).1.2-(c n).1.2
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 q0 hq0 hq0pos k hv
  obtain ⟨u,hu,hU⟩:=asepFiniteRangeReferenceCorrectorEnergyStrong ρ hρ hρ1 D hD p t hp ht hpos htpos q0 hq0 hq0pos hEq.symm.le S hS k hv
  obtain ⟨v,hvL,hvD,hvC⟩:=asepFiniteRangeSectorActualDifferenceStrongDual ρ hρ hρ1 D hD p q r t hp hq hr ht hpos hqpos hrpos htpos hD' hqpos' hrpos' hpos' htpos' S hS B hB hRate c a
    (fun n=>(asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p hp hpos q0 k n).trans (asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 t ht htpos q0 k n).symm) 2
    (asepFiniteRangeReferenceCorrectorActualDegree D hD ρ hρ hρ1 t ht htpos q0 k)
    (asepFiniteRangeReferenceCorrectorActualDegree D hD ρ hρ hρ1 p hp hpos q0 k) u hu
  obtain ⟨hrL,hrD,hrC⟩:=asepFiniteRangeReferenceResidualGridDual ρ hρ hρ1 D hD p t hp ht hpos htpos q0 hq0 hq0pos hx hy hEq.le K hK hcomp k hv
  have hwD:∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ w g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
    refine ⟨‖b0‖,norm_nonneg _,?_⟩
    intro g
    change ‖inner ℂ (asepFiniteRangeDriftCloud ρ D p k-actualPalmTaggedDriftCloud ρ q0 k) g.1‖≤_
    rw [hb0]
    exact norm_inner_le_norm _ _
  have H:=asepFiniteRangeCoreDualLimitAdd ρ hρ hρ1 D hD p hp hpos r0 s0 b v w hrL hvL hrD hvD hwD hrC hvC
  have he:∀n,f n=r0 n+s0 n+w:=fun n=>asepFiniteRangeReferenceCorrectorResidualEquation D hD ρ hρ hρ1 p t hp ht hpos htpos q0 hq0 hq0pos hEq.symm.le k n
  refine ⟨S u,b+v+w,hU,H.1.congr (fun n=>(he n).symm),H.2.1,?_⟩
  intro ε hε
  filter_upwards [H.2.2 ε hε] with n Hn
  intro g
  rw [he n]
  exact Hn g

#print axioms asepFiniteRangePhysicalReferenceResidualStrong
end
end ASEPTwoPin
