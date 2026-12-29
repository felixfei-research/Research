import ASEPFiniteRangeActualArrowPolarization
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCommonCylinderAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i))
    (u v:asepFiniteRangeCommonCylinderCore):
    inner ℂ u.1 (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos v)=
      inner ℂ (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' u) v.1:=by
  let a:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' u
  let b:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos v
  have H:=asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD p a.1 b.1 a.2 b.2
  change inner ℂ a.1.1 b.1.2=inner ℂ a.1.2 b.1.1 at H
  unfold a b at H
  rw [asepFiniteRangeCommonCylinderGraphLiftFirst,asepFiniteRangeCommonCylinderGraphLiftFirst] at H
  exact H

theorem asepFiniteRangeCommonCylinderDualSourceExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i))
    (u v:asepFiniteRangeCommonCylinderCore):
    inner ℂ (-(asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos u+
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' u)) v.1=
      inner ℂ (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u)
        (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v):=by
  have H:=asepFiniteRangeActualArrowPolarization ρ hρ hρ1 D hD p hp hpos
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos u)
    (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos v)
  rw [asepFiniteRangeCommonCylinderGraphLiftFirst,asepFiniteRangeCommonCylinderGraphLiftFirst] at H
  change inner ℂ (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos u)
    (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos v)=
    -(inner ℂ u.1 (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos v)+
      inner ℂ (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos u) v.1) at H
  rw [H,asepFiniteRangeCommonCylinderAdjoint ρ hρ hρ1 D hD p hp hpos hD' hpos',inner_neg_left,inner_add_left]
  ring

theorem asepFiniteRangeActualDualSourcesDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)):
    let E:=asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos
    Dense {b:E|∃f:GlobalCloudL2,∀g:asepFiniteRangeCommonCylinderCore,
      inner ℂ f g.1=inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)}:=by
  intro E
  apply (asepFiniteRangeCommonCylinderEnergyLiftDense ρ hρ hρ1 D hD p hp hpos).mono
  rintro _ ⟨u,rfl⟩
  exact ⟨_,asepFiniteRangeCommonCylinderDualSourceExact ρ hρ hρ1 D hD p hp hpos hD' hpos' u⟩

#print axioms asepFiniteRangeCommonCylinderAdjoint
#print axioms asepFiniteRangeCommonCylinderDualSourceExact
#print axioms asepFiniteRangeActualDualSourcesDense
end
end ASEPTwoPin
