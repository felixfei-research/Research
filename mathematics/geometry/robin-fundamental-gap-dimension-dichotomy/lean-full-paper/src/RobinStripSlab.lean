import RobinStripTrialBound
import RobinStripIntegralReadout
import RobinFiniteSupportStrong
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1300000
def stripSlab (l t:ℝ):Set (Point 2):={z|euclideanX z∈Icc l t ∧ |euclideanY z|≤1}
theorem strip_slab_compact (l t:ℝ):IsCompact (stripSlab l t):=by
  have he:stripSlab l t=robinPlaneCLE ⁻¹' (Icc l t×ˢIcc (-1:ℝ) 1):=by ext z;exact and_congr Iff.rfl abs_le
  rw [he]
  exact robinPlaneCLE.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
theorem strip_slab_weight_memLp (J:Set ℝ) (hJ:IsOpen J) (a b:ℝ) {g ψ:ℝ→ℝ}
    (hg:Continuous g) (hgc:HasCompactSupport g) (hψ:Continuous ψ)
    (hY:∀ z∈limitStrip J a b,|euclideanY z|≤1):
    MemLp ((limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b)))) 2 volume := by
  obtain ⟨M,hM⟩:=hgc.isCompact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let l:= -M
  let t:=M
  have hS:tsupport g⊆Icc l t:=fun x hx=>abs_le.mp (hM x hx)
  let S:=stripSlab l t
  let F (z:Point 2):=g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))
  have hF:Continuous F:=(hg.comp euclideanX_lipschitz.continuous).mul (hψ.comp (euclideanY_lipschitz.continuous.sub ((continuous_const.mul euclideanX_lipschitz.continuous).add continuous_const)))
  have hK:=strip_slab_compact l t
  have hM:Measurable ((limitStrip J a b).indicator F):=hF.measurable.indicator (limit_strip_open hJ a b).measurableSet
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hF.continuousOn
  have hSupp:∀ z∉S,(limitStrip J a b).indicator F z=0:=by
    intro z hz
    by_cases hZ:z∈limitStrip J a b
    · have hX:euclideanX z∉tsupport g:=fun h=>hz ⟨hS h,hY z hZ⟩
      rw [indicator_of_mem hZ]
      change g (euclideanX z)*ψ _=0
      rw [Function.notMem_support.mp (fun h=>hX (subset_tsupport _ h)),zero_mul]
    · rw [indicator_of_notMem hZ]
  apply finite_support_weight_memLp volume hK.measurableSet hK.measure_lt_top hM.aestronglyMeasurable
      (C:=max C 0) _ (ae_of_all _ hSupp)
  exact ae_of_all _ fun z=>by
    by_cases hz:z∈S
    · by_cases hZ:z∈limitStrip J a b
      · rw [indicator_of_mem hZ]
        exact (hC z hz).trans (le_max_left _ _)
      · rw [indicator_of_notMem hZ,abs_zero];exact le_max_right _ _
    · rw [hSupp z hz,abs_zero];exact le_max_right _ _
#print axioms strip_slab_compact
#print axioms strip_slab_weight_memLp
end RobinFull
