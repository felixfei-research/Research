import ASEPFiniteRangeNearestTaggedOrdinaryKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualOrdinaryWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (f:GlobalCloudL2) (g:asepFiniteRangeCommonCylinderCore):
    let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
    let H:=(lam:ℂ) • g.1-asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' g
    inner ℂ a.1.1 H=inner ℂ f g.1:=by
  intro a H
  let c:=asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' g
  have h1:=asepFiniteRangeClosedCylinderGraphAdjointPair ρ D hD p c.1 a.1 c.2 a.2
  have h2:inner ℂ a.1.2 g.1=inner ℂ a.1.1 c.1.2:=by
    have he:c.1.1=g.1:=asepFiniteRangeCommonCylinderGraphLiftFirst ρ hρ hρ1 _ hD' _ _ hpos' g
    rw [←he]
    calc
      _=star (inner ℂ c.1.1 a.1.2):=(inner_conj_symm (𝕜:=ℂ) _ _).symm
      _=star (inner ℂ c.1.2 a.1.1):=congrArg star h1
      _=_:=inner_conj_symm (𝕜:=ℂ) _ _
  have h3:(lam:ℂ) • a.1.1-a.1.2=f:=asepFiniteRangeActualResolventLinearExact ρ hρ hρ1 D hD p hp hpos lam hlam f
  unfold H
  rw [←h3,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h2]
  rfl

#print axioms asepFiniteRangeActualOrdinaryWeakEquation
end
end ASEPTwoPin
