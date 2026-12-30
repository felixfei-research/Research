import ASEP1DHeightBlockAverageEstimates
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightMovingPair (ρ:ℝ) (N:ℕ) (y c:ℝ) (T:NNReal) (z:ℤ) (t:NNReal) (η:ℤ→Bool):ℝ:=
  ∑k∈heightAffineClipBox N y c T,heightBoxWeight N (heightAffineClip y c T t) k*labCenteredOcc ρ η k*labCenteredOcc ρ η (k+z)
theorem heightMovingPair_decompose (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (hell:0<ell) (y c:ℝ) (T t:NNReal) (z:ℤ) (η:ℤ→Bool):
    heightMovingPair ρ N y c T z t η=
      (heightMovingBlockCentered ρ hρ hρ1 N ell y c T z t).1 η+
      (heightMovingBlockAverage ρ hρ hρ1 N ell y c T t).1 η:=by
  unfold heightMovingPair heightMovingBlockCentered
  rw [labWeightedBlockCentered_apply,heightMovingBlockAverage_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hcard:2≤(heightBlock ell k).card:=by rw [heightBlock_card];omega
  unfold heightBlock at hcard ⊢
  rw [labBlockCenteredCylinder_apply _ _ _ _ _ _ hcard,labBlockAverageCylinder_apply]
  simp only [id_eq]
  ring
theorem heightMovingPair_measurable (ρ:ℝ) (N:ℕ) (y c:ℝ) (T:NNReal) (z:ℤ):
    Measurable (fun q:ℝ×(ℤ→Bool)=>heightMovingPair ρ N y c T z q.1.toNNReal q.2):=by
  unfold heightMovingPair
  apply Finset.measurable_sum
  intro k hk
  exact (((heightMovingBoxWeight_measurable N y c T k).comp measurable_fst).mul
    ((labCenteredOcc_measurable ρ k).comp measurable_snd)).mul ((labCenteredOcc_measurable ρ (k+z)).comp measurable_snd)
theorem heightMovingPair_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (z:ℤ) (η:ℤ→Bool):
    |heightMovingPair ρ N y c T z t η|≤1:=by
  unfold heightMovingPair
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑k∈heightAffineClipBox N y c T,heightBoxWeight N (heightAffineClip y c T t) k:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul,abs_mul,abs_of_nonneg (heightBoxWeight_nonneg N _ _)]
      exact (mul_le_of_le_one_right (mul_nonneg (heightBoxWeight_nonneg N _ _) (abs_nonneg _)) (labCenteredOcc_bound ρ hρ hρ1 _ (k+z))).trans
        (mul_le_of_le_one_right (heightBoxWeight_nonneg N _ _) (labCenteredOcc_bound ρ hρ hρ1 _ k))
    _=1:=heightBoxWeight_mass N hN _ _ (heightAffineClipBox_support N y c T t)
theorem heightMovingPair_integralDecompose (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T t:NNReal) (z:ℤ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    (∫v in 0..(t:ℝ),heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal))=
      (∫v in 0..(t:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal))+
      (∫v in 0..(t:ℝ),(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal)):=by
  let F:=fun v:ℝ=>heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal)
  let G:=fun v:ℝ=>(heightMovingBlockAverage ρ hρ hρ1 N ell y c T v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  let H:=fun v:ℝ=>(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal)
  have he:∀v,F v=H v+G v:=fun v=>heightMovingPair_decompose ρ hρ hρ1 N ell hell y c T v.toNNReal z _
  let P:=fun v:ℝ=>((v,actualLabOccupation S a v.toNNReal):ℝ×(ℤ→Bool))
  have hP:Measurable P:=measurable_id.prodMk (heightAffine_occ_measurable S a)
  have hf:Measurable F:=by
    have h:=(heightMovingPair_measurable ρ N y c T z).comp hP
    change Measurable F at h
    exact h
  have hg:Measurable G:=by
    have h:=(heightMovingBlockAverage_measurable ρ hρ hρ1 N ell y c T).comp hP
    change Measurable G at h
    exact h
  obtain ⟨C,hC⟩:=heightMovingBlockAverage_bound ρ hρ hρ1 N ell y c T
  have hFI:=heightBounded_intervalIntegrable F hf 1 (fun v=>heightMovingPair_bound ρ hρ hρ1 N hN y c T v.toNNReal z _) 0 t
  have hGI:=heightBounded_intervalIntegrable G hg C (fun v=>hC _ _) 0 t
  have hH:H=fun v=>F v-G v:=by funext v;linarith [he v]
  change (∫v in 0..(t:ℝ),F v)=(∫v in 0..(t:ℝ),H v)+(∫v in 0..(t:ℝ),G v)
  rw [hH,intervalIntegral.integral_sub hFI hGI]
  ring
#print axioms heightMovingPair_decompose
#print axioms heightMovingPair_integralDecompose
end
end ASEP1D
