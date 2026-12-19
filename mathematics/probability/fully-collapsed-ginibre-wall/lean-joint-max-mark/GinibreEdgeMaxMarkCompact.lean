import GinibreEdgeMaxMarkBins

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

/-- Convergence of the true finite no-point probability for every Borel subset
of a compact box, valid for critical and strictly supercritical walls. -/
theorem edgeActual_compact_void_limit (P : BulkEnd) (K : ℝ → ℝ → ℂ)
    (H : EdgeHermiteInput P K) (hcut : EdgeCriticalDenseness P) (a L : ℝ)
    (ha : Real.sqrt 2 ≤ a) (V : Set ℝ) (hV : IsCompact V)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L ∧ x.2 ∈ V) :
    Tendsto (fun n => edgeNoPoint n a S) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) (fun _ => (-1:ℂ))
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2))) := by
  have hsupp (x : ℝ × ℝ) (hx : x ∉ S) : edgeVoidWeight S x = 0 := Set.indicator_of_notMem hx _
  rcases ha.eq_or_lt with hc | hs
  · subst a
    have h := edgeCritical_actual_compact_Laplace P K H hcut L V hV _ (edgeVoidWeight_measurable _ hS)
      (edgeVoidWeight_bound S) S hS hfin hcoord hsupp
    simpa only [edgeOfficial_void_eq,edge_void_on_restriction_eq_constant S hS] using h
  · have h := edge_actual_compact_Laplace P K H a L hs V hV _ (edgeVoidWeight_measurable _ hS)
      (edgeVoidWeight_bound S) S hS hfin hcoord hsupp
    simpa only [edgeOfficial_void_eq,edge_void_on_restriction_eq_constant S hS] using h

/-- Converging void probabilities give convergence of the good-top occupancy
events on any fixed ordered finite partition, by the exact difference of voids. -/
theorem edgeFinite_topBin_void_transfer (m : ℕ)
    (Fn Gn : ℕ → Fin m → ℂ) (F G : Fin m → ℂ)
    (hF : ∀ i, Tendsto (fun n => Fn n i) atTop (𝓝 (F i)))
    (hG : ∀ i, Tendsto (fun n => Gn n i) atTop (𝓝 (G i))) :
    Tendsto (fun n => ∑ i, (Fn n i-Gn n i)) atTop (𝓝 (∑ i, (F i-G i))) := by
  apply tendsto_finset_sum
  exact fun i _ => (hF i).sub (hG i)

lemma edge_mark_tailBox_early_support (s U V : ℝ) :
    bulkHalfPlane (edgeStripWindow s U V) < ∞ := by
  unfold bulkHalfPlane edgeStripWindow
  rw [Measure.prod_prod]
  have hv : (volume : Measure ℝ).restrict (Ioi 0) ≤ volume := Measure.restrict_le_self
  exact ENNReal.mul_lt_top ((hv _).trans_lt (by simp [Real.volume_Icc])) (by simp [Real.volume_Icc])

#print axioms edgeActual_compact_void_limit
end
end GinibreWall
