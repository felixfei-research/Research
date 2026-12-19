import AABPoissonScoreIsometry
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem genuine_poisson_predictable_score_variance_le {Y : Type*} [MeasurableSpace Y]
    [DecidableEq (ℝ×Y)] (r : ℝ≥0) (μ : Measure ℝ) (ν : Measure Y)
    [IsProbabilityMeasure μ] [NoAtoms μ] [IsProbabilityMeasure ν]
    (score : (ℝ×Y) → Finset (ℝ×Y) → ℝ) {B : ℝ} (hB : 0≤B)
    (hscore : ∀ z past, ‖score z past‖≤B)
    (hm : ∀ k, Measurable (fun p : (ℝ×Y) × (Fin k → ℝ×Y) =>
      score p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore r (μ.prod ν) Prod.fst score k)) :
    poissonRectangleExpected r (μ.prod ν) (fun k x =>
      ((∑ i : Fin k,score (x i) (strictMarkedHistory Prod.fst x (x i).1)) -
        (r:ℝ)*∫ z,score z (strictMarkedHistory Prod.fst x z.1) ∂μ.prod ν)^2) ≤ (r:ℝ)*B^2 := by
  rw [genuine_poisson_predictable_score_isometry r μ ν score hB hscore hm hG]
  let ξ := μ.prod ν
  let A (k : ℕ) (p : (ℝ×Y)×(Fin k → ℝ×Y)) :=
    (score p.1 (strictMarkedHistory Prod.fst p.2 p.1.1))^2
  have hA (k : ℕ) (p : (ℝ×Y)×(Fin k → ℝ×Y)) : ‖A k p‖≤B^2 := by
    rw [show A k p = (score p.1 (strictMarkedHistory Prod.fst p.2 p.1.1))^2 from rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hscore _ _) _
  rw [poissonRectangle_predictable_compensator r ξ Prod.fst (fun z past => (score z past)^2)
    (sq_nonneg B) (fun z past => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hscore _ _) _)
    (fun k => (hm k).pow_const 2)]
  apply mul_le_mul_of_nonneg_left _ r.coe_nonneg
  change (∑' k,poissonPMFReal r k * ∫ p,A k p ∂ξ.prod (Measure.pi fun _ : Fin k => ξ)) ≤ B^2
  let f (k : ℕ) := poissonPMFReal r k * ∫ p,A k p ∂ξ.prod (Measure.pi fun _ : Fin k => ξ)
  have H (k : ℕ) :
      ‖∫ p,A k p ∂ξ.prod (Measure.pi fun _ : Fin k => ξ)‖ ≤ B^2 := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ:=ξ.prod (Measure.pi fun _ : Fin k => ξ)) (ae_of_all _ (hA k))
  have hf (k : ℕ) : ‖f k‖ ≤ poissonPMFReal r k*B^2 := by
    unfold f
    rw [norm_mul,Real.norm_of_nonneg poissonPMFReal_nonneg]
    exact mul_le_mul_of_nonneg_left (H k) poissonPMFReal_nonneg
  have hs := (poissonPMFRealSum r).mul_right (B^2)
  have ht : Summable f := hs.summable.of_norm_bounded hf
  have hu : (∑' k,f k)≤∑' k,poissonPMFReal r k*B^2 :=
    ht.tsum_le_tsum (fun k => (le_abs_self _).trans (hf k)) hs.summable
  rw [hs.tsum_eq] at hu
  simpa using hu

#print axioms genuine_poisson_predictable_score_variance_le
end AABFluid
