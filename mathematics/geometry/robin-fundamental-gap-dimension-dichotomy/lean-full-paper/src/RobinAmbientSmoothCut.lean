import RobinAmbientCutRestrict
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 800000
def smoothBulkLp (A : Region dim) (f : Point dim→ℝ) (hf : Continuous f) : BulkL2 A.carrier :=
  (cont_memLp_bounded_region A.compactClosure subset_closure A.open_carrier.measurableSet hf).toLp f
theorem ambient_smooth_cut (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    (f : Point dim→ℝ) (hf : Continuous f) :
    ambientEmbed D A (smoothBulkLp D f hf)=ambientCut D A (smoothBulkLp A f hf) := by
  have H : endoLpRestrict (Measure.restrict_mono hDA le_rfl) (smoothBulkLp A f hf)=smoothBulkLp D f hf := by
    unfold smoothBulkLp
    exact endo_Lp_restrict_actual _ _
  rw [←H]
  exact ambient_cut_restrict D A hDA _
theorem ambient_smooth_mass (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    ambientEmbed D A (massMap D.carrier (H1SmoothValue D f hf).val)=ambientCut D A (smoothBulkLp A f hf.continuous) :=
  ambient_smooth_cut D A hDA f hf.continuous
theorem ambient_smooth_partial (D A : Region dim) (hDA : D.carrier⊆A.carrier)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    ambientEmbed D A (partialMap D.carrier i (H1SmoothValue D f hf).val)=
      ambientCut D A (smoothBulkLp A (bulkPartial i f) (partial_continuous hf i)) :=
  ambient_smooth_cut D A hDA _ (partial_continuous hf i)
#print axioms ambient_smooth_cut
#print axioms ambient_smooth_mass
#print axioms ambient_smooth_partial
end RobinFull
