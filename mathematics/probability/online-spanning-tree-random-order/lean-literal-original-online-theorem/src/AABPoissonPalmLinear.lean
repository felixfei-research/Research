import AABPoissonGenuineRectangle
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1100000

theorem poisson_real_count_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ => (k:ℝ)*poissonPMFReal r k) (r:ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  have hs := (poissonPMFRealSum r).mul_left (r:ℝ)
  have hE : (fun k : ℕ => ((k+1:ℕ):ℝ)*poissonPMFReal r (k+1)) =
      fun k : ℕ => (r:ℝ)*poissonPMFReal r k := by
    funext k
    simpa [Nat.cast_add] using poisson_count_shift r k
  rw [hE]
  simpa using hs

theorem poissonRectangle_mecke_linear {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X)
    [IsProbabilityMeasure ν] (G : (k : ℕ) → X × (Fin k → X) → ℝ)
    (hG : ∀ k, Integrable (G k) (ν.prod (Measure.pi fun _ : Fin k => ν)))
    {B : ℝ} (hB : 0≤B) (hGB : ∀ k p, ‖G k p‖≤B*((k:ℝ)+1)) :
    poissonRectangleExpected r ν (actualMarkedPointSum G) =
      (r:ℝ)*(∑' k : ℕ, poissonPMFReal r k * ∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν)) := by
  let A (k : ℕ) := poissonPMFReal r k * ∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν)
  let C (k : ℕ) := poissonPMFReal r k *
    ∫ x, actualMarkedPointSum G k x ∂Measure.pi (fun _ : Fin k => ν)
  have hs0 : Summable (fun k : ℕ => poissonPMFReal r k * (B*((k:ℝ)+1))) := by
    have H := ((poisson_real_count_hasSum r).summable.add (poissonPMFRealSum r).summable).mul_left B
    convert H using 1
    funext k
    ring
  have hs : Summable A := by
    apply hs0.of_norm_bounded
    intro k
    change ‖poissonPMFReal r k * (∫ p,G k p ∂ν.prod (Measure.pi fun _ : Fin k => ν))‖ ≤ poissonPMFReal r k * _
    rw [norm_mul,Real.norm_of_nonneg poissonPMFReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ poissonPMFReal_nonneg
    have H := norm_integral_le_of_norm_le_const (μ := ν.prod (Measure.pi fun _ : Fin k => ν))
      (ae_of_all _ (hGB k))
    simpa [Measure.real] using H
  have hc (k : ℕ) : C (k+1) = (r:ℝ)*A k := by
    unfold C A
    rw [markedPoint_deletion_integral ν G hG k]
    rw [← mul_assoc, mul_comm (poissonPMFReal r (k+1)) ((k:ℝ)+1),poisson_count_shift,mul_assoc]
  have hc0 : C 0 = 0 := by simp [C,actualMarkedPointSum]
  have H := hs.hasSum.mul_left (r:ℝ)
  have hcH : HasSum (fun k => C (k+1)) ((r:ℝ)*(∑' k, A k)) := by
    convert H using 1
    funext k
    exact hc k
  have hcH' : HasSum C ((r:ℝ)*(∑' k, A k)) := by
    apply (hasSum_nat_add_iff' 1).1
    simpa [hc0] using hcH
  exact hcH'.tsum_eq

#print axioms poissonRectangle_mecke_linear
