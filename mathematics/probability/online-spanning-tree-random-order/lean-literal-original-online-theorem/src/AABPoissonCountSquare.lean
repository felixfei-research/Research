import AABPoissonPalmLinear
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid

theorem poisson_real_count_square_hasSum (r : ℝ≥0) :
    HasSum (fun k : ℕ => (k:ℝ)^2*poissonPMFReal r k) ((r:ℝ)^2+r) := by
  rw [← hasSum_nat_add_iff' 1]
  have hs := ((poisson_real_count_hasSum r).add (poissonPMFRealSum r)).mul_left (r:ℝ)
  have hE : (fun k : ℕ => ((k+1:ℕ):ℝ)^2*poissonPMFReal r (k+1)) =
      fun k : ℕ => (r:ℝ)*((k:ℝ)*poissonPMFReal r k+poissonPMFReal r k) := by
    funext k
    rw [Nat.cast_add, Nat.cast_one, pow_two, mul_assoc, poisson_count_shift]
    push_cast
    ring
  rw [hE]
  convert hs using 1 <;> simp <;> ring

theorem poissonRectangle_quadratic_series {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : (k : ℕ) → (Fin k → X) → ℝ) {B : ℝ} (hB : 0≤B)
    (hF : ∀ k, ∀ᵐ x ∂Measure.pi (fun _ : Fin k => ν), ‖F k x‖ ≤ B*((k:ℝ)+1)^2) :
    Summable (fun k => poissonPMFReal r k * ∫ x,F k x ∂Measure.pi (fun _ : Fin k => ν)) := by
  have hs0 : Summable (fun k : ℕ => poissonPMFReal r k * (B*((k:ℝ)+1)^2)) := by
    have H := (((poisson_real_count_square_hasSum r).summable.add
      ((poisson_real_count_hasSum r).summable.mul_left 2)).add
      (poissonPMFRealSum r).summable).mul_left B
    convert H using 1
    funext k
    ring
  apply hs0.of_norm_bounded
  intro k
  rw [norm_mul,Real.norm_of_nonneg poissonPMFReal_nonneg]
  apply mul_le_mul_of_nonneg_left _ poissonPMFReal_nonneg
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (hF k)

#print axioms poissonRectangle_quadratic_series
#print axioms poisson_real_count_square_hasSum
end AABFluid
