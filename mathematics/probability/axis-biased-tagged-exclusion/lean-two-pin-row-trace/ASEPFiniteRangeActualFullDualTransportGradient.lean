import ASEPFiniteRangeActualEnergyTransportGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualTransportGradient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D E:Finset Site) (hD:∀z∈D,z≠0) (hE:∀z∈E,z≠0)
    (p q:Site→ℝ) (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈E,q i)
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos→L[ℂ]
      asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 E hE q hq hqpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 E hE q hq hqpos f)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos) (e:ASEPFiniteRangeArrowIndex E):
    let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    asepFiniteRangeArrowGradientCoeff ρ E q (A b).1 e=(Real.sqrt lam:ℂ)*(S (A b).2).1 e:=by
  intro A
  have hd:=asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos' b
  have hc:IsClosed {x|asepFiniteRangeArrowGradientCoeff ρ E q (A x).1 e=(Real.sqrt lam:ℂ)*(S (A x).2).1 e}:=
    isClosed_eq ((asepFiniteRangeArrowGradientCoeffContinuous ρ E q e).comp (continuous_fst.comp A.continuous))
      (continuous_const.mul ((seqEvalCLM _ e).continuous.comp (continuous_subtype_val.comp (S.continuous.comp (continuous_snd.comp A.continuous)))))
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  let f:=asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD p hp hpos u
  let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
  change asepFiniteRangeArrowGradientCoeff ρ E q (A u.1).1 e=(Real.sqrt lam:ℂ)*(S (A u.1).2).1 e
  unfold A
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]
  change asepFiniteRangeArrowGradientCoeff ρ E q ((Real.sqrt lam:ℂ) • a.1.1:GlobalCloudL2) e=
    (Real.sqrt lam:ℂ)*(S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos a)).1 e
  rw [asepFiniteRangeActualEnergyTransportGraph ρ hρ hρ1 D E hD hE p q hp hq hpos hqpos S hS a,
    lp.coeFn_smul]
  exact asepFiniteRangeArrowGradientCoeffSmul ρ E q (Real.sqrt lam:ℂ) a.1.1 e

#print axioms asepFiniteRangeActualFullDualTransportGradient
end
end ASEPTwoPin
