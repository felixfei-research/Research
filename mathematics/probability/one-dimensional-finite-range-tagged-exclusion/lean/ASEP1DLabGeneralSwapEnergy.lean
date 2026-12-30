import ASEP1DLabGeneratingWord
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labEdgeDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u z:ℤ):ℝ:=
  linePermDistance ρ hρ hρ1 F (Equiv.swap u (u+z))
theorem labEdgeDistance_nonneg (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u z:ℤ):0≤labEdgeDistance ρ hρ hρ1 F u z:=norm_nonneg _
theorem labSwap_sqSplit (η:ℤ→Bool) (x z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ):
    (F (η∘Equiv.swap x (x+z))-F η)^2=
      (F (labArrowUpdate η x z)-F η)^2+(F (labArrowUpdate η (x+z) (-z))-F η)^2:=by
  rw [labSwapGateIdentity η x z hz F,labSwapGateIdentity η (x+z) (-z) (neg_ne_zero.mpr hz) F]
  rw [show x+z+(-z)=x by ring,Equiv.swap_comm (x+z) x]
  cases hx:η x <;> cases hy:η (x+z)
  · rw [labSwap_equalBits η x (x+z) (hx.trans hy.symm)]
    simp
  · simp
  · simp
  · rw [labSwap_equalBits η x (x+z) (hx.trans hy.symm)]
    simp
theorem labArrowDiffSq_oppositePoint (η:ℤ→Bool) (x z:ℤ) (hz:z≠0) (F:(ℤ→Bool)→ℝ):
    (F (labArrowUpdate (η∘Equiv.swap x (x+z)) x z)-F (η∘Equiv.swap x (x+z)))^2=
      (F (labArrowUpdate η (x+z) (-z))-F η)^2:=by
  rw [labSwapGateIdentity (η∘Equiv.swap x (x+z)) x z hz F,labSwapGateIdentity η (x+z) (-z) (neg_ne_zero.mpr hz) F]
  rw [show x+z+(-z)=x by ring,Equiv.swap_comm (x+z) x]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have h:(η∘Equiv.swap x (x+z))∘Equiv.swap x (x+z)=η:=by
    funext u
    simp [Function.comp_apply]
  rw [h]
  by_cases H:η (x+z)=true ∧ η x=false
  · simp only [H,if_true];ring
  · simp only [H,if_false,sub_self]
theorem labArrowDiffSq_oppositeMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x z:ℤ) (hz:z≠0):
    (∫η,(F.1 (labArrowUpdate η x z)-F.1 η)^2 ∂palmMeasure ρ hρ hρ1)=
      ∫η,(F.1 (labArrowUpdate η (x+z) (-z))-F.1 η)^2 ∂palmMeasure ρ hρ hρ1:=by
  let e:=Equiv.swap x (x+z)
  let H:=fun η=>(F.1 (labArrowUpdate η x z)-F.1 η)^2
  have HM:Measurable H:=((F.2.1.comp (labArrowUpdate_measurable x z)).sub F.2.1).pow_const 2
  have E:(∫η,H (η∘e) ∂palmMeasure ρ hρ hρ1)=∫η,H η ∂palmMeasure ρ hρ hρ1:=by
    rw [←integral_map (linePermutation_measurable e).aemeasurable HM.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1 e]
  unfold H e at E
  simp_rw [labArrowDiffSq_oppositePoint _ x z hz] at E
  exact E.symm
theorem labEdgeDistance_sqMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x z:ℤ) (hz:z≠0):
    labEdgeDistance ρ hρ hρ1 F x z ^ 2=2*(∫η,(F.1 (labArrowUpdate η x z)-F.1 η)^2 ∂palmMeasure ρ hρ hρ1):=by
  unfold labEdgeDistance linePermDistance
  rw [lineCylinderLp_normSq]
  change (∫η,(F.1 (η∘Equiv.swap x (x+z))-F.1 η)^2 ∂palmMeasure ρ hρ hρ1)=_
  simp_rw [labSwap_sqSplit _ x z hz]
  rw [integral_add (labArrowDiffSq_integrable ρ hρ hρ1 F x z) (labArrowDiffSq_integrable ρ hρ hρ1 F (x+z) (-z)),←labArrowDiffSq_oppositeMean ρ hρ hρ1 F x z hz]
  ring
theorem labEdgeDistance_reverse (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x z:ℤ):
    labEdgeDistance ρ hρ hρ1 F x z=labEdgeDistance ρ hρ hρ1 F (x+z) (-z):=by
  unfold labEdgeDistance
  rw [show x+z+(-z)=x by ring,Equiv.swap_comm (x+z) x]
#print axioms labEdgeDistance_nonneg
#print axioms labSwap_sqSplit
#print axioms labArrowDiffSq_oppositePoint
#print axioms labArrowDiffSq_oppositeMean
#print axioms labEdgeDistance_sqMean
#print axioms labEdgeDistance_reverse
end
end ASEP1D
