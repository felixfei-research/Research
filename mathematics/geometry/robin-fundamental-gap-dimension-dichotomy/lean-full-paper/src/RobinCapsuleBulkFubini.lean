import RobinCapsuleNormalizedBulk
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2300000
def capNormalizedPull (d:ℕ) (D ε:ℝ) (F:Ambient d→ℝ) : ℝ×CrossSection d→ℝ:=(capNormalizedRegion d D ε).indicator (F∘capCrossPull d ε)
theorem cap_normalized_region_measurable (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):
    MeasurableSet (capNormalizedRegion d D ε) := by
  have H:capNormalizedRegion d D ε=capCrossPull d ε ⁻¹' actualCapsule d D ε:=by ext p;exact (cap_cross_pull_mem d hε hD p).symm
  rw [H]
  have hM:Measurable (capCrossPull d ε):=by
    change Measurable ((capCrossPullEquiv d ε hε.ne'):ℝ×CrossSection d→Ambient d)
    exact (capCrossPullEquiv d ε hε.ne').measurable
  exact hM (capsule_open d D ε).measurableSet
theorem cap_normalized_pull_integrable (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {F:Ambient d→ℝ} (hF:IntegrableOn F (actualCapsule d D ε) volume):
    Integrable (capNormalizedPull d D ε F) (volume:Measure (ℝ×CrossSection d)) := by
  let e:=capCrossPullEquiv d ε hε.ne'
  have he:(e:ℝ×CrossSection d→Ambient d)=capCrossPull d ε:=rfl
  have hI:Integrable ((actualCapsule d D ε).indicator F) volume:=(integrable_indicator_iff (capsule_open d D ε).measurableSet).2 hF
  have hM:Integrable ((actualCapsule d D ε).indicator F) (Measure.map e (volume:Measure (ℝ×CrossSection d))) := by
    rw [he,cap_cross_pull_map d hε]
    exact hI.smul_measure ENNReal.ofReal_ne_top
  have H:Integrable (((actualCapsule d D ε).indicator F)∘e) (volume:Measure (ℝ×CrossSection d)):=hM.comp_aemeasurable e.measurable.aemeasurable
  apply H.congr
  exact ae_of_all _ fun p=>by
    change (actualCapsule d D ε).indicator F (capCrossPull d ε p)=capNormalizedPull d D ε F p
    unfold capNormalizedPull
    by_cases hp:p∈capNormalizedRegion d D ε
    · rw [indicator_of_mem hp,indicator_of_mem ((cap_cross_pull_mem d hε hD p).2 hp)];rfl
    · rw [indicator_of_notMem hp,indicator_of_notMem (fun hz=>hp ((cap_cross_pull_mem d hε hD p).1 hz))]
theorem cap_normalized_fubini (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {F:Ambient d→ℝ} (hF:IntegrableOn F (actualCapsule d D ε) volume):
    (∫ z in actualCapsule d D ε,F z)=ε^(d+1)*(∫ y in ball (0:CrossSection d) 1,∫ x in Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y),F (capCrossPull d ε (x,y))) := by
  rw [cap_normalized_bulk_integral d hε hD,←integral_indicator (cap_normalized_region_measurable d hε hD)]
  change _*(∫ p,capNormalizedPull d D ε F p ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod_symm _ (cap_normalized_pull_integrable d hε hD hF),←integral_indicator measurableSet_ball]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    by_cases hy:y∈ball (0:CrossSection d) 1
    · rw [indicator_of_mem hy,←integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (capNormalizedRegion d D ε).indicator (F∘capCrossPull d ε) (x,y)=(Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y)).indicator (fun t=>F (capCrossPull d ε (t,y))) x
        by_cases hx:x∈Ioo (-(D/2-ε+ε*halfHeight y)) (D/2-ε+ε*halfHeight y)
        · rw [indicator_of_mem hx,indicator_of_mem (show (x,y)∈capNormalizedRegion d D ε from ⟨hy,hx⟩)];rfl
        · rw [indicator_of_notMem hx,indicator_of_notMem (show (x,y)∉capNormalizedRegion d D ε from fun H=>hx H.2)]
    · rw [indicator_of_notMem hy,←integral_zero ℝ ℝ]
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (capNormalizedRegion d D ε).indicator (F∘capCrossPull d ε) (x,y)=0
        rw [indicator_of_notMem (show (x,y)∉capNormalizedRegion d D ε from fun H=>hy H.1)]
#print axioms cap_normalized_pull_integrable
#print axioms cap_normalized_fubini
end RobinFull
