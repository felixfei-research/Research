import ASEPFiniteRangeActualMassDualExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualWeakEquation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos) (g:asepFiniteRangeCommonCylinderCore):
    let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    let H:=(lam:ℂ) • g.1-asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' g
    inner ℂ (A b).1 H=(Real.sqrt lam:ℂ)*inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  intro A H
  have hd:=asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos' b
  have hc:IsClosed {x|inner ℂ (A x).1 H=(Real.sqrt lam:ℂ)*inner ℂ x.1
      (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)}:=
    isClosed_eq ((continuous_fst.comp A.continuous).inner continuous_const)
      (continuous_const.mul (continuous_subtype_val.inner continuous_const))
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  let f:=asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD p hp hpos u
  let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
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
  have h4:inner ℂ a.1.1 H=inner ℂ f g.1:=by
    unfold H
    rw [←h3,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h2]
    rfl
  change inner ℂ (A u.1).1 H=(Real.sqrt lam:ℂ)*inner ℂ u.1.1 _
  unfold A
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]
  change inner ℂ ((Real.sqrt lam:ℂ) • a.1.1) H=(Real.sqrt lam:ℂ)*inner ℂ u.1.1 _
  rw [inner_smul_left,Complex.conj_ofReal,h4]
  exact congrArg (fun z=>(Real.sqrt lam:ℂ)*z) (u.2.choose_spec g)

#print axioms asepFiniteRangeActualFullDualWeakEquation
end
end ASEPTwoPin
