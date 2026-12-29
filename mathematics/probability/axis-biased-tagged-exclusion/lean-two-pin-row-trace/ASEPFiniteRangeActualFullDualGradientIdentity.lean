import ASEPFiniteRangeActualFullDualWeakEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualFullDualGradientIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (hpos':0<∑i∈D.image (fun z=>-z),p (-i)) (lam:ℝ) (hlam:0<lam)
    (b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos) (e:ASEPFiniteRangeArrowIndex D):
    let A:=asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p hp hpos hD' hpos' lam hlam
    asepFiniteRangeArrowGradientCoeff ρ D p (A b).1 e=(Real.sqrt lam:ℂ)*(A b).2.1 e:=by
  intro A
  have hd:=asepFiniteRangeActualDualSourceInclusionDense ρ hρ hρ1 D hD p hp hpos hD' hpos' b
  have hc:IsClosed {x|asepFiniteRangeArrowGradientCoeff ρ D p (A x).1 e=(Real.sqrt lam:ℂ)*(A x).2.1 e}:=
    isClosed_eq ((asepFiniteRangeArrowGradientCoeffContinuous ρ D p e).comp (continuous_fst.comp A.continuous))
      (continuous_const.mul ((seqEvalCLM _ e).continuous.comp (continuous_subtype_val.comp (continuous_snd.comp A.continuous))))
  apply (closure_minimal _ hc) hd
  rintro _ ⟨u,rfl⟩
  let f:=asepFiniteRangeActualDualSourceMap ρ hρ hρ1 D hD p hp hpos u
  let a:=asepFiniteRangeActualResolventLinear ρ hρ hρ1 D hD p hp hpos lam hlam f
  change asepFiniteRangeArrowGradientCoeff ρ D p (A u.1).1 e=(Real.sqrt lam:ℂ)*(A u.1).2.1 e
  unfold A
  rw [asepFiniteRangeActualFullEnergyDualResolventEq]
  change asepFiniteRangeArrowGradientCoeff ρ D p ((Real.sqrt lam:ℂ) • a.1.1:GlobalCloudL2) e=
    (Real.sqrt lam:ℂ)*asepFiniteRangeArrowGradientCoeff ρ D p a.1.1 e
  rw [lp.coeFn_smul]
  exact asepFiniteRangeArrowGradientCoeffSmul ρ D p (Real.sqrt lam:ℂ) a.1.1 e

#print axioms asepFiniteRangeActualFullDualGradientIdentity
end
end ASEPTwoPin
