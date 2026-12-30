import ASEP1DTaggedArrowPalmPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem tagUpdate_measurable (z:ℤ):Measurable (tagUpdate z):=by
  apply measurable_pi_iff.mpr
  intro x
  have h:MeasurableSet {η:ℤ→Bool|η (squeeze z)=false}:=(measurableSet_singleton _).preimage (measurable_pi_apply _)
  have H:Measurable (fun η:ℤ→Bool=>if η (squeeze z)=false then η (physicalTagIndex z x) else η x):=Measurable.ite h (measurable_pi_apply _) (measurable_pi_apply _)
  change Measurable (fun η:ℤ→Bool=>tagUpdate z η x)
  convert H using 1
  ext η
  unfold tagUpdate
  cases η (squeeze z)<;>simp
theorem bulkUpdate_measurable (z u:ℤ):Measurable (bulkUpdate z u):=by
  apply measurable_pi_iff.mpr
  intro x
  have h:MeasurableSet {η:ℤ→Bool|bulkGate z u η=true}:=(measurableSet_singleton _).preimage (bulkGate_measurable z u)
  exact Measurable.ite h (measurable_pi_apply _) (measurable_pi_apply _)
def markedArrowUpdate (u z:ℤ) (η:ℤ→Bool):ℤ→Bool:=if u=0 then tagUpdate z η else bulkUpdate z u η
def markedArrowCost (u z:ℤ) (F:(ℤ→Bool)→ℝ) (η:ℤ→Bool):ℝ:=(F (markedArrowUpdate u z η)-F η)^2
theorem markedArrowUpdate_measurable (u z:ℤ):Measurable (markedArrowUpdate u z):=by
  unfold markedArrowUpdate
  split_ifs
  · exact tagUpdate_measurable z
  · exact bulkUpdate_measurable z u
theorem markedArrowCost_measurable (u z:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):Measurable (markedArrowCost u z F):=
  ((hF.comp (markedArrowUpdate_measurable u z)).sub hF).pow_const 2
theorem markedArrowCost_bound (u z:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (η:ℤ→Bool):
    0≤markedArrowCost u z F η∧markedArrowCost u z F η≤(2*C)^2:=by
  unfold markedArrowCost
  constructor
  · positivity
  · have H:|F (markedArrowUpdate u z η)-F η|≤2*C:=(abs_sub _ _).trans (by linarith [hC (markedArrowUpdate u z η),hC η])
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
#print axioms tagUpdate_measurable
#print axioms bulkUpdate_measurable
#print axioms markedArrowUpdate_measurable
#print axioms markedArrowCost_measurable
#print axioms markedArrowCost_bound
end
end ASEP1D
