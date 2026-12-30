import ASEP1DLabGeneratorEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem labSwap_equalBits (η:ℤ→Bool) (x y:ℤ) (h:η x=η y):η∘Equiv.swap x y=η:=by
  funext z
  by_cases hx:z=x
  · subst z;simp [h]
  · by_cases hy:z=y
    · subst z;simp [h]
    · simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx hy]
theorem labNearestSwap_sqSplit (η:ℤ→Bool) (x:ℤ) (F:(ℤ→Bool)→ℝ):
    (F (η∘Equiv.swap x (x+1))-F η)^2=
      (F (labArrowUpdate η x 1)-F η)^2+(F (labArrowUpdate η (x+1) (-1))-F η)^2:=by
  rw [labSwapGateIdentity η x 1 (by norm_num) F,labSwapGateIdentity η (x+1) (-1) (by norm_num) F]
  rw [show x+1+(-1:ℤ)=x by ring,Equiv.swap_comm (x+1) x]
  cases hx:η x <;> cases hy:η (x+1)
  · rw [labSwap_equalBits η x (x+1) (hx.trans hy.symm)]
    simp [hx,hy]
  · simp [hx,hy]
  · simp [hx,hy]
  · rw [labSwap_equalBits η x (x+1) (hx.trans hy.symm)]
    simp [hx,hy]
theorem labAdjacentDistance_sq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x:ℤ):
    labAdjacentDistance ρ hρ hρ1 F x ^ 2=
      ∫η,(F.1 (η∘Equiv.swap x (x+1))-F.1 η)^2 ∂palmMeasure ρ hρ hρ1:=by
  unfold labAdjacentDistance linePermDistance
  rw [lineCylinderLp_normSq]
  rfl
theorem labArrowDiffSq_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (u z:ℤ):
    Integrable (fun η=>(F.1 (labArrowUpdate η u z)-F.1 η)^2) (palmMeasure ρ hρ hρ1):=by
  obtain ⟨H,⟨C,hC⟩,_⟩:=F.2
  exact boundedDifference_square_integrable ρ hρ hρ1 _ H C hC _ _ (labArrowUpdate_measurable u z) measurable_id
theorem labAdjacentDistance_sqSplit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (x:ℤ):
    labAdjacentDistance ρ hρ hρ1 F x ^ 2=
      (∫η,(F.1 (labArrowUpdate η x 1)-F.1 η)^2 ∂palmMeasure ρ hρ hρ1)+(∫η,(F.1 (labArrowUpdate η (x+1) (-1))-F.1 η)^2 ∂palmMeasure ρ hρ hρ1):=by
  rw [labAdjacentDistance_sq]
  simp_rw [labNearestSwap_sqSplit]
  exact integral_add (labArrowDiffSq_integrable ρ hρ hρ1 F x 1) (labArrowDiffSq_integrable ρ hρ hρ1 F (x+1) (-1))
#print axioms labSwap_equalBits
#print axioms labNearestSwap_sqSplit
#print axioms labAdjacentDistance_sq
#print axioms labArrowDiffSq_integrable
#print axioms labAdjacentDistance_sqSplit
end
end ASEP1D
