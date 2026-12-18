import GinibreBulkLaplaceFinite

open MeasureTheory Filter Set Real Complex Matrix
open scoped ENNReal Topology BigOperators Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

lemma bulk_series_support_restrict (n k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hsupp : ∀ x ∉ S, h x = 0) :
    bulkPlainWeightedMoment n k y₀ a h =
      ∫ x : Fin k → ℝ × ℝ, (∏ i, h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) k x
        ∂(Measure.pi (fun _ => bulkHalfPlane.restrict S)) := by
  let T := Set.univ.pi (fun _ : Fin k => S)
  let F := fun x : Fin k → ℝ × ℝ => (∏ i,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) k x
  have hT : MeasurableSet T := MeasurableSet.univ_pi (fun _ => hS)
  have hr : (bulkPhysicalMu k).restrict T = Measure.pi (fun _ : Fin k => bulkHalfPlane.restrict S) :=
    Measure.restrict_pi_pi (fun _ : Fin k => bulkHalfPlane) (fun _ => S)
  unfold bulkPlainWeightedMoment
  rw [← hr,← integral_indicator hT]
  apply integral_congr_ae
  filter_upwards [] with x
  change F x = T.indicator F x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hz : ∃ i : Fin k, x i ∉ S := by
      by_contra h
      push_neg at h
      exact hx (fun i _ => h i)
    obtain ⟨i,hi⟩ := hz
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hsupp _ hi),zero_mul]

theorem bulk_actual_finite_Laplace_compact_limit (y₀ a L : ℝ) (ha : √2 ≤ a) (hy : y₀^2 < 2)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hfin : bulkHalfPlane S < ∞)
    (hcoord : ∀ x ∈ S, |x.1| ≤ L) (hsupp : ∀ x ∉ S, h x = 0) :
    Tendsto (fun n => bulkFiniteLaplace n y₀ a h) atTop
      (𝓝 (bulkFredholmSeries (bulkHalfPlane.restrict S) h
        (fun x y => bulkPrintedKernel y₀ a x.1 x.2 y.1 y.2))) := by
  let μ := bulkHalfPlane.restrict S
  letI : IsFiniteMeasure μ := ⟨by simpa [μ,hS] using hfin⟩
  have hμ : ∀ᵐ x ∂μ, |x.1| ≤ L := (ae_restrict_mem hS).mono hcoord
  have ha' := bulk_actual_Fredholm_series μ h hm hb L y₀ a hμ ha hy
  have h1 (n : ℕ) : bulkFiniteLaplace n y₀ a h =
      bulkFredholmSeries μ h (fun x y => bulkKernelFinite n y₀ a x.1 x.2 y.1 y.2) := by
    rw [bulk_actual_finite_Laplace_series n y₀ a h hm hb]
    unfold bulkFredholmSeries
    congr 1
    funext k
    unfold bulkFredholmTerm μ
    rw [bulk_series_support_restrict n k y₀ a h S hS hsupp]
    rfl
  simp_rw [h1]
  exact ha'

#print axioms bulk_actual_finite_Laplace_compact_limit
end
end GinibreWall
