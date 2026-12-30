import ASEP1DRankStepMeanBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem actualRankStepAbs_cross_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (r e s d:NNReal) (hrs:r+e≤s) (he:0<e) (hd:0<d)
    (hse:(8*(∑z∈S,p z))*(e:ℝ)≤1/2) (hsd:(8*(∑z∈S,p z))*(d:ℝ)≤1/2):
    (∫a,actualRankStepAbs S a r e*actualRankStepAbs S a s d ∂pathLaw S ρ hρ hρ1 p hp)≤
      rankStepMomentBound S p e*rankStepMomentBound S p d:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let T:Finset NNReal:={r,r+e,s}
  have hs:s∈T:=by simp [T]
  have ht:∀x∈T,x≤s:=by
    intro x hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (le_add_of_nonneg_right (zero_le e)).trans hrs
    · exact hrs
    · exact le_rfl
  obtain ⟨i,hi⟩:=actualPalmMarkedTimeGridContains T ⟨s,hs⟩ r (by simp [T])
  obtain ⟨j,hj⟩:=actualPalmMarkedTimeGridContains T ⟨s,hs⟩ (r+e) (by simp [T])
  let w:=fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>|rankStepTest S (a i) (a j)|
  let C:=rankStepMomentBound S p d
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have hm:0≤rankStepBound S:=(abs_nonneg _).trans (rankStepTest_bound S (default:ASEPFiniteRangeMarkedState D) default)
  have hpair:Measurable (fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>(a i,a j)):=(measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hw0:Measurable w:=continuous_abs.measurable.comp ((rankStepTest_jointMeasurable S).comp hpair)
  have H:=asepFiniteRangeMarkedHistoryPairWeightedBound D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd T hs ht w
    hw0
    (rankStepBound S) (fun a=>⟨abs_nonneg _,rankStepTest_bound S (a i) (a j)⟩)
    (fun z=>|rankStepTest S z.1 z.2|) (fun _=>C)
    (continuous_abs.measurable.comp (rankStepTest_jointMeasurable S)) measurable_const (rankStepBound S+C)
    (fun z=>⟨abs_nonneg _,(rankStepTest_bound S z.1 z.2).trans (le_add_of_nonneg_right hC)⟩)
    (fun _=>⟨hC,le_add_of_nonneg_left hm⟩)
    (fun u=>(le_abs_self _).trans (rankStep_abs_transition_bound S p hp u (d:ℝ) d.2 hsd))
  have hw:∀a,w (asepFiniteRangeMarkedHistoryEval D T ⟨s,hs⟩ a)=actualRankStepAbs S a r e:=by
    intro a;unfold w asepFiniteRangeMarkedHistoryEval actualRankStepAbs;rw [hi,hj]
  simp_rw [hw] at H
  change (∫a,actualRankStepAbs S a r e*actualRankStepAbs S a s d ∂pathLaw S ρ hρ hρ1 p hp)≤
    ∫a,actualRankStepAbs S a r e*C ∂pathLaw S ρ hρ hρ1 p hp at H
  rw [integral_mul_const] at H
  exact H.trans (mul_le_mul_of_nonneg_right (actualRankStepAbs_mean_bound S ρ hρ hρ1 p hp hpos r e he hse) hC)
#print axioms actualRankStepAbs_cross_bound
end
end ASEP1D
