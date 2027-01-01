import RobinAlignedAxialAE
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
theorem real_memLp_norm_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2=∫ x,f x^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [pow_two]
theorem aligned_remainder_L2_contract (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    ‖(aligned_bulk_remainder_memLp K β hm hf).toLp (alignedBulkRemainder K β f)‖≤‖hf.toLp f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [real_memLp_norm_sq_integral,real_memLp_norm_sq_integral]
  exact aligned_bulk_remainder_mass_contract K β hm hf
theorem aligned_remainder_L2_difference (K : DiameterAlignedBody) (β : ℝ) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier))
    (hg : MemLp g 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    ‖(aligned_bulk_remainder_memLp K β hmf hf).toLp (alignedBulkRemainder K β f)-
      (aligned_bulk_remainder_memLp K β hmg hg).toLp (alignedBulkRemainder K β g)‖≤‖hf.toLp f-hg.toLp g‖ := by
  let F:=aligned_bulk_remainder_memLp K β hmf hf
  let G:=aligned_bulk_remainder_memLp K β hmg hg
  let H:=aligned_bulk_remainder_memLp K β (hmf.sub hmg) (hf.sub hg)
  have he : H.toLp (alignedBulkRemainder K β (fun z=>f z-g z))=
      F.toLp (alignedBulkRemainder K β f)-G.toLp (alignedBulkRemainder K β g) := by
    apply Lp.ext
    filter_upwards [H.coeFn_toLp,F.coeFn_toLp,G.coeFn_toLp,Lp.coeFn_sub (F.toLp _) (G.toLp _),
      aligned_bulk_remainder_sub_ae K β hmf hmg hf hg] with z hz hfz hgz hsub hR
    rw [hz,hsub]
    change alignedBulkRemainder K β (fun z=>f z-g z) z=F.toLp _ z-G.toLp _ z
    rw [hfz,hgz,hR]
  change ‖F.toLp _-G.toLp _‖≤_
  rw [←he,←MemLp.toLp_sub hf hg]
  exact aligned_remainder_L2_contract K β (hmf.sub hmg) (hf.sub hg)
#print axioms real_memLp_norm_sq_integral
#print axioms aligned_remainder_L2_contract
#print axioms aligned_remainder_L2_difference
end RobinFull
