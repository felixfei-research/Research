import AABPoissonPhysicalVariance
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem poissonRectangleLaw_integrable_of_quadratic {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : PoissonRectangleSample X → ℝ) (hm : Measurable F) {B : ℝ} (hB : 0≤B)
    (hF : ∀ k (x : Fin k → X), ‖F ⟨k,x⟩‖≤B*((k:ℝ)+1)^2) :
    Integrable F (poissonRectangleLaw r ν) := by
  refine ⟨hm.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral poissonRectangleLaw
  rw [lintegral_sum_measure]
  let m (k : ℕ) := Measure.pi (fun _ : Fin k => ν)
  let g (k : ℕ) := poissonPMFReal r k * (B*((k:ℝ)+1)^2)
  have hs : Summable g := by
    have H := (((poisson_real_count_square_hasSum r).summable.add
      ((poisson_real_count_hasSum r).summable.mul_left 2)).add
      (poissonPMFRealSum r).summable).mul_left B
    convert H using 1
    funext k
    unfold g
    ring
  have hn (k : ℕ) : 0≤g k := mul_nonneg poissonPMFReal_nonneg (by positivity)
  have hle (k : ℕ) :
      (∫⁻ s, ‖F s‖ₑ ∂(ENNReal.ofReal (poissonPMFReal r k)) •
        ((m k).map (Sigma.mk (β:=fun k : ℕ => Fin k→X) k))) ≤ ENNReal.ofReal (g k) := by
    rw [lintegral_smul_measure,lintegral_map hm.enorm (poissonRectangleSigma_inclusion_measurable k),
      show g k = poissonPMFReal r k * (B*((k:ℝ)+1)^2) by rfl,
      ENNReal.ofReal_mul poissonPMFReal_nonneg]
    apply mul_le_mul_left'
    trans ∫⁻ _ : Fin k→X, ENNReal.ofReal (B*((k:ℝ)+1)^2) ∂m k
    · apply lintegral_mono
      intro x
      change ‖F ⟨k,x⟩‖ₑ ≤ ENNReal.ofReal (B*((k:ℝ)+1)^2)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF k x)
    · simp
  exact (ENNReal.tsum_le_tsum hle).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact ENNReal.ofReal_lt_top)

#print axioms poissonRectangleLaw_integrable_of_quadratic
end AABFluid
