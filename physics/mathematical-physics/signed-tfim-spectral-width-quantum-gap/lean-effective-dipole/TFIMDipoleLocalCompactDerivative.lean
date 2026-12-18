import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace SignedTFIM
open MeasureTheory Set Metric Filter
open scoped Topology
theorem dipole_localCompact_derivative {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y)
    (K : Set Y) (hK : IsCompact K) (hKm : MeasurableSet K) (hfin : μ K ≠ ⊤)
    (F F' : ℝ → Y → ℝ) (t d : ℝ) (hd : 0 < d)
    (hF : ContinuousOn (fun p : ℝ × Y => F p.1 p.2) (closedBall t d ×ˢ K))
    (hF' : ContinuousOn (fun p : ℝ × Y => F' p.1 p.2) (closedBall t d ×ˢ K))
    (hD : ∀ s ∈ ball t d, ∀ y ∈ K, HasDerivAt (F · y) (F' s y) s) :
    HasDerivAt (fun r => ∫ y in K, F r y ∂μ) (∫ y in K, F' t y ∂μ) t := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t d).prod hK).exists_bound_of_continuousOn hF'
  have hbound : ∀ᵐ y ∂μ.restrict K, ∀ x ∈ ball t d, ‖F' x y‖ ≤ C := by
    apply (ae_restrict_mem hKm).mono
    intro y hy x hx
    exact hC (x,y) ⟨ball_subset_closedBall hx,hy⟩
  have hFi (u : ℝ) (hu : u ∈ closedBall t d) : ContinuousOn (F u) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hu,hy⟩)
  have hF'i (u : ℝ) (hu : u ∈ closedBall t d) : ContinuousOn (F' u) K :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hu,hy⟩)
  have hc : t ∈ closedBall t d := mem_closedBall_self hd.le
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa [Measure.restrict_apply hKm] using lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hFi t hc)
  have hI : Integrable (F t) (μ.restrict K) :=
    (integrable_const B).mono' ((hFi t hc).aestronglyMeasurable hKm) ((ae_restrict_mem hKm).mono hB)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hd
    ((show ∀ᶠ u in 𝓝 t, u ∈ ball t d from Metric.ball_mem_nhds t hd).mono
      (fun u hu => (hFi u (ball_subset_closedBall hu)).aestronglyMeasurable hKm))
    hI ((hF'i t hc).aestronglyMeasurable hKm)
    hbound (integrable_const C) ((ae_restrict_mem hKm).mono (fun y hy s hs => hD s hs y hy))).2
#print axioms dipole_localCompact_derivative
end SignedTFIM
