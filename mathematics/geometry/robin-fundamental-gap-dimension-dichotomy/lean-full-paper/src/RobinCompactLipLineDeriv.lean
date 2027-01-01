import RobinPhysicalSurface
import RobinBoundedLipschitzProducts
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1300000
theorem compact_lip_lineDeriv_integrable {f:Point dim→ℝ} {C:ℝ≥0} (hF:LipschitzWith C f) (hfc:HasCompactSupport f) (v:Point dim):
    Integrable (fun x=>lineDeriv ℝ f x v) volume := by
  let g (x:Point dim):=fderiv ℝ f x v
  have hgc:HasCompactSupport g:=hfc.fderiv_apply ℝ v
  have hgm:Measurable g:=((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp (measurable_fderiv ℝ f)
  have hB (x:Point dim):‖g x‖≤(C:ℝ)*‖v‖:=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _))
  have hgi:Integrable g volume:=by
    letI:IsFiniteMeasure (volume.restrict (tsupport g)):=⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hgc.isCompact.measure_lt_top (μ:=(volume:Measure (Point dim)))⟩
    have hI:Integrable g (volume.restrict (tsupport g)):=Integrable.of_bound hgm.aestronglyMeasurable _ (Eventually.of_forall hB)
    change IntegrableOn g (tsupport g) volume at hI
    have hm:MeasurableSet (tsupport g):=isClosed_closure.measurableSet
    have HI:Integrable ((tsupport g).indicator g) volume:=(integrable_indicator_iff hm).2 hI
    have HE:(tsupport g).indicator g=g:=indicator_eq_self.mpr (subset_tsupport g)
    rwa [HE] at HI
  apply hgi.congr
  filter_upwards [hF.ae_differentiableAt (μ:=(volume:Measure (Point dim)))] with x hx
  exact (hx.lineDeriv_eq_fderiv).symm
#print axioms compact_lip_lineDeriv_integrable
end RobinFull
