import TFIMDipoleGaussianBallConvolution
import TFIMDipoleGaussianOffDiagonalLimit

namespace SignedTFIM
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000 in
theorem gaussSmear_cutoff_entry (a b r : ℝ) (c d u v : GaussianE) :
    (∫ x in Metric.closedBall c r, gaussBallPotentialD a b d u x v r) =
      ∫ p in Metric.closedBall c r ×ˢ Metric.closedBall d r,
        (∫ t in Ioc a b, gaussDD t (p.1-p.2) u v) ∂(volume.prod volume) := by
  let T := Ioc a b
  let X := Metric.closedBall c r
  let Y := Metric.closedBall d r
  let μ := (volume : Measure ℝ).restrict T
  let ν := (volume : Measure GaussianE).restrict X
  let ξ := (volume : Measure GaussianE).restrict Y
  let f (t : ℝ) (x y : GaussianE) : ℝ := gaussDD t (x-y) u v
  have hcont : Continuous (fun p : (GaussianE × GaussianE) × ℝ => f p.2 p.1.1 p.1.2) := by
    unfold f gaussDD gaussK
    fun_prop
  have hx (x : GaussianE) : Integrable (fun p : ℝ × GaussianE => f p.1 x p.2)
      (μ.prod ξ) := by
    have h : Continuous (fun p : ℝ × GaussianE => f p.1 x p.2) := by
      unfold f gaussDD gaussK
      fun_prop
    change Integrable _ ((volume.restrict T).prod (volume.restrict Y))
    rw [Measure.prod_restrict]
    exact ((h.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall d r)))).mono_set
      (fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩)
  have hin (x : GaussianE) : gaussBallPotentialD a b d u x v r =
      ∫ y, ∫ t, f t x y ∂μ ∂ξ := by
    unfold gaussBallPotentialD
    rw [← Measure.prod_restrict]
    exact integral_prod_symm _ (hx x)
  have hcont' : Continuous (fun p : GaussianE × GaussianE =>
      ∫ t, f t p.1 p.2 ∂μ) := by
    have hf : Continuous (fun p : GaussianE × GaussianE =>
        ∫ t in Icc a b, f t p.1 p.2 ∂μ) :=
      gaussianCompact_continuous μ (Icc a b) isCompact_Icc measurableSet_Icc
        (measure_ne_top _ _) (fun (p : GaussianE × GaussianE) (t : ℝ) => f t p.1 p.2) hcont
    have he : μ.restrict (Icc a b) = μ := by
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr]
      exact fun _ h => ⟨h.1.le,h.2⟩
    simpa only [he] using hf
  have hi : Integrable (fun p : GaussianE × GaussianE => ∫ t, f t p.1 p.2 ∂μ) (ν.prod ξ) := by
    change Integrable _ ((volume.restrict X).prod (volume.restrict Y))
    rw [Measure.prod_restrict]
    exact hcont'.continuousOn.integrableOn_compact ((isCompact_closedBall c r).prod (isCompact_closedBall d r))
  change (∫ x, gaussBallPotentialD a b d u x v r ∂ν) =
      ∫ p, (∫ t, f t p.1 p.2 ∂μ) ∂((volume.prod volume).restrict (X ×ˢ Y))
  simp_rw [hin]
  rw [← Measure.prod_restrict]
  exact (integral_prod _ hi).symm
#print axioms gaussSmear_cutoff_entry
end SignedTFIM
namespace SignedTFIM
open MeasureTheory Set Filter
open scoped Topology
theorem gaussSmear_entry_tendsto (c d u v : GaussianE) (r : ℝ)
    (hr : 0≤r) (hsep : 2*r < ‖c-d‖) :
    Tendsto (fun n : ℕ =>
      (∫ x in Metric.closedBall c r,
        gaussBallPotentialD (((n:ℝ)+1)⁻¹) ((n:ℝ)+1) d u x v r) /
        gaussHalfMoment 1 0) atTop
      (𝓝 (∫ p in Metric.closedBall c r ×ˢ Metric.closedBall d r,
        gaussPhysicalDipole (p.1-p.2) u v ∂(volume.prod volume))) := by
  have h (n : ℕ) :
      (∫ x in Metric.closedBall c r, gaussBallPotentialD (((n:ℝ)+1)⁻¹) ((n:ℝ)+1) d u x v r) /
        gaussHalfMoment 1 0 =
      ∫ p in Metric.closedBall c r ×ˢ Metric.closedBall d r,
          gaussCutoffMixed n (p.1-p.2) u v ∂(volume.prod volume) := by
    rw [gaussSmear_cutoff_entry, ← integral_div]
    rfl
  simpa only [h] using gaussOffDiagonal_ball_tendsto c d u v r hr hsep
#print axioms gaussSmear_entry_tendsto
end SignedTFIM
