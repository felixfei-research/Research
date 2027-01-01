import RobinCapsuleMeanDeriv
import RobinCapsuleBulkFubini
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1800000
def capStripMeasure (d:ℕ) (a:ℝ):Measure (ℝ×CrossSection d):=
  (volume.restrict (Ioo (-a) a)).prod (volume.restrict (ball 0 1))
theorem cap_strip_integrable (d:ℕ) (a:ℝ) {F:ℝ×CrossSection d→ℝ} (hF:Continuous F):
    Integrable F (capStripMeasure d a) := by
  unfold capStripMeasure
  rw [Measure.prod_restrict]
  apply (ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall (0:CrossSection d) 1)) hF.continuousOn).mono_set
  exact prod_mono Ioo_subset_Icc_self ball_subset_closedBall
theorem cap_strip_integral_swap (d:ℕ) (a:ℝ) {F:ℝ×CrossSection d→ℝ} (hF:Continuous F):
    (∫ x in Ioo (-a) a,∫ y in ball (0:CrossSection d) 1,F (x,y))=
      ∫ y in ball (0:CrossSection d) 1,∫ x in Ioo (-a) a,F (x,y) := by
  have H:=cap_strip_integrable d a hF
  exact (integral_prod _ H).symm.trans (integral_prod_symm _ H)
theorem cap_strip_le_full (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {F:Ambient d→ℝ} (hF:Continuous F) (hF0:∀ z,0≤F z):
    ε^(d+1)*(∫ x in Ioo (-(D/2-ε)) (D/2-ε),∫ y in ball (0:CrossSection d) 1,F (capCrossPull d ε (x,y)))≤∫ z in actualCapsule d D ε,F z := by
  let K:=capsuleActualCentered d D ε hε hD
  have hI:IntegrableOn F (actualCapsule d D ε) volume:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hF).integrable (by norm_num)
  rw [cap_normalized_bulk_integral d hε hD]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε.le _)
  let a:=D/2-ε
  let G:=F∘capCrossPull d ε
  have hG:Continuous G:=hF.comp (cap_cross_pull_continuous d ε)
  have hS:Integrable G (capStripMeasure d a):=cap_strip_integrable d a hG
  change (∫ x in Ioo (-a) a,∫ y in ball (0:CrossSection d) 1,G (x,y))≤∫ p in capNormalizedRegion d D ε,G p
  rw [←integral_prod _ hS]
  have hSE:capStripMeasure d a=(volume:Measure (ℝ×CrossSection d)).restrict (Ioo (-a) a ×ˢ ball 0 1):=Measure.prod_restrict _ _
  rw [Measure.prod_restrict]
  have hSub:Ioo (-a) a ×ˢ ball (0:CrossSection d) 1⊆capNormalizedRegion d D ε:=by
    intro p hp
    have h0:=mul_nonneg hε.le (Real.sqrt_nonneg (1-‖p.2‖^2))
    exact ⟨hp.2,⟨by change -(a+ε*halfHeight p.2)<p.1; unfold halfHeight; linarith [hp.1.1],by change p.1<a+ε*halfHeight p.2;unfold halfHeight;linarith [hp.1.2]⟩⟩
  have hGI:IntegrableOn G (capNormalizedRegion d D ε) volume:=(integrable_indicator_iff (cap_normalized_region_measurable d hε hD)).1 (cap_normalized_pull_integrable d hε hD hI)
  exact integral_mono_measure (Measure.restrict_mono hSub le_rfl) (ae_of_all _ fun p=>hF0 _) hGI
#print axioms cap_strip_integrable
#print axioms cap_strip_integral_swap
#print axioms cap_strip_le_full
end RobinFull
