import ASEP1DRelativeBulkCountBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem actualRelativeBulkStep_cross_bound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (r e s d:NNReal) (hrs:r+e≤s) (he:0<e) (hd:0<d)
    (hse:(8*(∑z∈S,p z))*(e:ℝ)≤1/2) (hsd:(8*(∑z∈S,p z))*(d:ℝ)≤1/2):
    (∫a,actualRelativeBulkStep S b w a r e*actualRelativeBulkStep S b w a s d ∂pathLaw S ρ hρ hρ1 p hp)≤
      relativeBulkStepMomentBound S p b w e*relativeBulkStepMomentBound S p b w d:=by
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
  let W:=fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>relativeBulkCountTest S b w (a i) (a j)
  let C:=relativeBulkStepMomentBound S p b w d
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (hp w)) (mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sq_nonneg _))
  have hm:0≤(1:ℝ):=(abs_nonneg _).trans (relativeBulkCountTest_bound S b w (default:ASEPFiniteRangeMarkedState D) default)
  have hpair:Measurable (fun a:Fin (actualPalmMarkedTimeSize T+1)→ASEPFiniteRangeMarkedState D=>(a i,a j)):=(measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hw0:Measurable W:=(relativeBulkCountTest_jointMeasurable S b w).comp hpair
  have H:=asepFiniteRangeMarkedHistoryPairWeightedBound D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd T hs ht W
    hw0
    ((1:ℝ)) (fun a=>⟨relativeBulkCountTest_nonneg S b w (a i) (a j),(le_abs_self _).trans (relativeBulkCountTest_bound S b w (a i) (a j))⟩)
    (fun z=>relativeBulkCountTest S b w z.1 z.2) (fun _=>C)
    (relativeBulkCountTest_jointMeasurable S b w) measurable_const ((1:ℝ)+C)
    (fun z=>⟨relativeBulkCountTest_nonneg S b w z.1 z.2,((le_abs_self _).trans (relativeBulkCountTest_bound S b w z.1 z.2)).trans (le_add_of_nonneg_right hC)⟩)
    (fun _=>⟨hC,le_add_of_nonneg_left hm⟩)
    (fun u=>(relativeBulkCount_transition_bound S hS p hp b w hb hw u d hsd))
  have hwEq:∀a,W (asepFiniteRangeMarkedHistoryEval D T ⟨s,hs⟩ a)=actualRelativeBulkStep S b w a r e:=by
    intro a;unfold W asepFiniteRangeMarkedHistoryEval actualRelativeBulkStep;rw [hi,hj]
  simp_rw [hwEq] at H
  change (∫a,actualRelativeBulkStep S b w a r e*actualRelativeBulkStep S b w a s d ∂pathLaw S ρ hρ hρ1 p hp)≤
    ∫a,actualRelativeBulkStep S b w a r e*C ∂pathLaw S ρ hρ hρ1 p hp at H
  rw [integral_mul_const] at H
  exact H.trans (mul_le_mul_of_nonneg_right (actualRelativeBulkStep_mean_bound S hS ρ hρ hρ1 p hp hpos b w hb hw r e he hse) hC)
#print axioms actualRelativeBulkStep_cross_bound
end
end ASEP1D
