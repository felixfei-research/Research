import ASEPFiniteRangeActualFullDualGradientIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualWeakMassUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (lam:ℝ) (hlam:0<lam)
    (m n:GlobalCloudL2)
    (hEq:∀g:asepFiniteRangeCommonCylinderCore,
      inner ℂ m ((lam:ℂ) • g.1-asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos g)=
      inner ℂ n ((lam:ℂ) • g.1-asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos g)):m=n:=by
  let J:=innerSL ℂ (m-n)
  have hclosed:IsClosed {v:GlobalCloudL2|inner ℂ (m-n) v=0}:=isClosed_eq (continuous_const.inner continuous_id) continuous_const
  let R:=asepFiniteRangeCylinderResolventRange ρ D p lam
  have hs:R≤LinearMap.ker J.toLinearMap:=by
    unfold R asepFiniteRangeCylinderResolventRange
    apply Submodule.span_le.mpr
    rintro z ⟨V,g,hG,rfl⟩
    let u:asepFiniteRangeCommonCylinderCore:=⟨actualPalmCylinderLp V g hG,⟨V,hG⟩⟩
    have hh:=hEq u
    rw [asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD p hp hpos u V hG] at hh
    change inner ℂ m ((lam:ℂ) • actualPalmCylinderLp V g hG-asepFiniteRangeCylinderGeneratorLp ρ D p V g hG)=
      inner ℂ n ((lam:ℂ) • actualPalmCylinderLp V g hG-asepFiniteRangeCylinderGeneratorLp ρ D p V g hG) at hh
    change inner ℂ (m-n) _=0
    rw [inner_sub_left,hh,sub_self]
  have hd: m-n∈closure (R:Set GlobalCloudL2):=by
    rw [←Submodule.topologicalClosure_coe,asepFiniteRangeCylinderResolventDense ρ hρ hρ1 D hD p hp lam hlam]
    simp
  have H:(m-n)∈{v:GlobalCloudL2|inner ℂ (m-n) v=0}:=
    closure_minimal (fun x hx=>hs hx) hclosed hd
  exact sub_eq_zero.mp (inner_self_eq_zero.mp H)

theorem asepFiniteRangeActualFullDualUnique (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (x:GlobalCloudL2×asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hweak:∀g:asepFiniteRangeCommonCylinderCore,
      inner ℂ x.1 ((lam:ℂ) • g.1-asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 (D.image (fun z=>-z)) hD' (fun z=>p (-z)) (fun z=>hp _) hpos' g)=
        (Real.sqrt lam:ℂ)*inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    (hgrad:∀e:ASEPFiniteRangeArrowIndex D,asepFiniteRangeArrowGradientCoeff ρ D p x.1 e=(Real.sqrt lam:ℂ)*x.2.1 e):
    x=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam b:=by
  let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
  have he:x.1=(A b).1:=asepFiniteRangeActualWeakMassUnique ρ hρ hρ1 _ hD' _ _ hpos' lam hlam _ _ (fun g=>
    (hweak g).trans (asepFiniteRangeActualFullDualWeakEquation ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam b g).symm)
  apply Prod.ext he
  apply Subtype.ext
  apply lp.ext
  funext e
  have h1:=hgrad e
  have h2:=asepFiniteRangeActualFullDualGradientIdentity ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam b e
  change asepFiniteRangeArrowGradientCoeff ρ D p (A b).1 e=(Real.sqrt lam:ℂ)*(A b).2.1 e at h2
  rw [he,h2] at h1
  have hs:(Real.sqrt lam:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hlam).ne'
  exact mul_left_cancel₀ hs h1.symm

#print axioms asepFiniteRangeActualWeakMassUnique
#print axioms asepFiniteRangeActualFullDualUnique
end
end ASEPTwoPin
