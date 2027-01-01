import RobinCapsuleNormalizedForms
import RobinCapsuleBulkFubini
import RobinCapsuleStripFubini
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1900000
def capFullSlice (d:ℕ) (D ε:ℝ) (F:Ambient d→ℝ) (y:CrossSection d):ℝ:=
  ∫ x in Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y),F (capCrossPull d ε (x,y))
theorem cap_full_slice_integrable (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {F:Ambient d→ℝ} (hF:Continuous F):
    IntegrableOn (capFullSlice d D ε F) (ball 0 1) volume := by
  let K:=capsuleActualCentered d D ε hε hD
  have hI:IntegrableOn F (actualCapsule d D ε) volume:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hF).integrable (by norm_num)
  have H:=(cap_normalized_pull_integrable d hε hD hI).integral_prod_right
  apply H.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  unfold capFullSlice
  rw [←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change (capNormalizedRegion d D ε).indicator (F∘capCrossPull d ε) (x,y)=(Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y)).indicator (fun t=>F (capCrossPull d ε (t,y))) x
    by_cases hx:x∈Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y)
    · rw [indicator_of_mem hx,indicator_of_mem (show (x,y)∈capNormalizedRegion d D ε from ⟨hy,hx⟩)];rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,y)∉capNormalizedRegion d D ε from fun H=>hx H.2)]
theorem cap_full_slice_readout (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {F:Ambient d→ℝ} (hF:Continuous F):
    (∫ z in actualCapsule d D ε,F z)/ε^(d+1)=∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε F y := by
  let K:=capsuleActualCentered d D ε hε hD
  have hI:IntegrableOn F (actualCapsule d D ε) volume:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hF).integrable (by norm_num)
  rw [cap_normalized_fubini d hε hD hI]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hε.ne')
theorem cap_full_axial_le_grad (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ y in ball (0:CrossSection d) 1,capFullSlice d D ε (fun z=>(bulkPartial 0 f z)^2) y)≤capNormGrad d D ε f := by
  rw [←cap_full_slice_readout d hε hD ((partial_continuous hf 0).pow 2),capNormGrad]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hε.le _)
  let K:=capsuleActualCentered d D ε hε hD
  have hI (F:Ambient d→ℝ) (hF:Continuous F):IntegrableOn F (actualCapsule d D ε) volume:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hF).integrable (by norm_num)
  apply integral_mono_ae (hI _ ((partial_continuous hf 0).pow 2)) (hI _ (gradient_sq_continuous hf))
  exact ae_of_all _ fun z=>Finset.single_le_sum (fun i _=>sq_nonneg (bulkPartial i f z)) (Finset.mem_univ 0)
#print axioms cap_full_slice_integrable
#print axioms cap_full_slice_readout
#print axioms cap_full_axial_le_grad
end RobinFull
