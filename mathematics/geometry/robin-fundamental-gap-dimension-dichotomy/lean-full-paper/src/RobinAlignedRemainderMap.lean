import RobinAlignedRemainderL2
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 800000
def alignedRemainderLp (K : DiameterAlignedBody) (β : ℝ)
    (f : BulkL2 (alignedRobinRegion K).carrier) : BulkL2 (alignedRobinRegion K).carrier :=
  (aligned_bulk_remainder_memLp K β (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp (alignedBulkRemainder K β f)
theorem aligned_remainderLp_ae (K : DiameterAlignedBody) (β : ℝ) (f : BulkL2 (alignedRobinRegion K).carrier) :
    alignedRemainderLp K β f=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] alignedBulkRemainder K β f :=
  MemLp.coeFn_toLp _
theorem aligned_remainderLp_lipschitz (K : DiameterAlignedBody) (β : ℝ) :
    LipschitzWith 1 (alignedRemainderLp K β) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hF : (Lp.memLp f).toLp (fun z=>f z)=f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hG : (Lp.memLp g).toLp (fun z=>g z)=g := Lp.ext (Lp.memLp g).coeFn_toLp
  have H:=aligned_remainder_L2_difference K β (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable (Lp.memLp f) (Lp.memLp g)
  change ‖alignedRemainderLp K β f-alignedRemainderLp K β g‖≤_ at H
  rw [hF,hG] at H
  simpa [dist_eq_norm] using H
theorem aligned_remainderLp_of_memLp (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    alignedRemainderLp K β (hf.toLp f)=
      (aligned_bulk_remainder_memLp K β hm hf).toLp (alignedBulkRemainder K β f) := by
  let F:=hf.toLp f
  have H:=aligned_remainder_L2_difference K β (Lp.stronglyMeasurable F).measurable hm (Lp.memLp F) hf
  have he : (Lp.memLp F).toLp (fun z=>F z)=F:=Lp.ext (Lp.memLp F).coeFn_toLp
  rw [he] at H
  change ‖alignedRemainderLp K β F-(aligned_bulk_remainder_memLp K β hm hf).toLp (alignedBulkRemainder K β f)‖≤‖F-F‖ at H
  rw [sub_self,norm_zero] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
#print axioms aligned_remainderLp_ae
#print axioms aligned_remainderLp_lipschitz
#print axioms aligned_remainderLp_of_memLp
end RobinFull
