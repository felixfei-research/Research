import ASEPFiniteRangeRawTagArrowField
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeDetourRawExact (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (i j:{z:Site // z∈D}) (hi:0<p i.val) (k:Fin 2):
    asepFiniteRangeDetourReadout D p i j (asepFiniteRangeRawTagArrowField ρ D p k)=
      (actualPalmSiteAxis k (i.val):ℂ)*(1-(ρ:ℂ)):=by
  have hi':(Real.sqrt (p i.val):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hi).ne'
  let e:=i.val
  let w:=j.val
  unfold asepFiniteRangeDetourReadout
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (Real.sqrt (p i.val):ℂ)⁻¹*asepFiniteRangeRawTagArrowCoeff ρ D p k (i,Sum.inr (),∅)+
    (Real.sqrt (p j.val):ℂ)⁻¹*asepFiniteRangeRawTagArrowCoeff ρ D p k (j,Sum.inl e,∅)-
    (Real.sqrt (p i.val):ℂ)⁻¹*asepFiniteRangeRawTagArrowCoeff ρ D p k (i,Sum.inl w,∅)-
    (Real.sqrt (p i.val):ℂ)⁻¹*asepFiniteRangeRawTagArrowCoeff ρ D p k (i,Sum.inl (w-e),∅)-
    (Real.sqrt (p j.val):ℂ)⁻¹*asepFiniteRangeRawTagArrowCoeff ρ D p k (j,Sum.inl (-e),∅)=_
  simp [asepFiniteRangeRawTagArrowCoeff,←mul_assoc,hi']

theorem asepFiniteRangeDetourGradientLimitZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i j:{z:Site // z∈D})
    (hi:0<p i.val) (hj:0<p j.val) (he:i.val≠0) (hw:j.val≠0) (hew:i.val+j.val≠0) (hwe:j.val-i.val≠0)
    (a:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (u:ASEPFiniteRangeArrowL2 D)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (a n)) atTop (𝓝 u)):
    asepFiniteRangeDetourReadout D p i j u=0:=by
  have H:∀n,asepFiniteRangeDetourReadout D p i j (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (a n))=0:=by
    intro n
    apply asepFiniteRangeDetourGradientEmptyCancellation ρ D p i j hi hj he hw hew hwe ((a n).1.1:GlobalCloudL2)
    intro d
    rfl
  have HT:=((asepFiniteRangeDetourReadout D p i j).continuous.tendsto u).comp hU
  change Tendsto (fun n=>asepFiniteRangeDetourReadout D p i j (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (a n))) atTop (𝓝 (asepFiniteRangeDetourReadout D p i j u)) at HT
  simp_rw [H] at HT
  exact tendsto_nhds_unique HT tendsto_const_nhds

#print axioms asepFiniteRangeDetourRawExact
#print axioms asepFiniteRangeDetourGradientLimitZero
end
end ASEPTwoPin
