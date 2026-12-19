import AABPoissonMaximal
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem genuine_cheap_poisson_grid_maximal {n : ℕ} (hn : 2≤n) {h M B : ℝ}
    (hh : 0<h) (hM : 0<M) (hB : 0≤B)
    (score : CheapPhysicalOffer n → Finset (CheapPhysicalOffer n) → ℝ)
    (hscore : ∀ z past, ‖score z past‖ ≤ B/n) {K : ℕ} (τ : Fin K→ℝ) {ε : ℝ} (hε : 0<ε)
    (hm : ∀ k, Measurable (fun p : CheapPhysicalOffer n × (Fin k → CheapPhysicalOffer n) =>
      gridRunningPoissonScore (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
        Prod.fst score τ ε p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore (cheapPoissonRate n h M)
      (cheapPhysicalClockFirstLaw n h M) Prod.fst
      (gridRunningPoissonScore (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
        Prod.fst score τ ε) k)) :
    ε^2 * (poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)).real
      {s | ∃ i : Fin K,
        ε ≤ ‖strictScoreCentered (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
          Prod.fst score (τ i) (strictMarkedHistory Prod.fst s.2 (τ i))‖} ≤ h*M*B^2/(2*n) := by
  let b := poissonRawTime h
  let c := poissonRawLabelPrice n M
  haveI : IsFiniteMeasure b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : IsFiniteMeasure c := by dsimp [c,poissonRawLabelPrice]; infer_instance
  have H := cheapPoisson_clock_first n h M
  have he : ((cheapPoissonRate n h M : ℝ≥0) : ℝ≥0∞) = b Set.univ * c Set.univ := by
    rw [← cheapPoissonIntensity_mass n hh.le hM.le,← Measure.prod_prod,Set.univ_prod_univ,
      ← H.map_eq,Measure.map_apply H.measurable MeasurableSet.univ,Set.preimage_univ]
  have hmass : b Set.univ * c Set.univ ≠ 0 := by
    rw [← he]
    exact_mod_cast (cheapPoissonRate_pos hn hh hM).ne'
  haveI := normPoissonMeasure_probability b (fun hz => hmass (by rw [hz,zero_mul]))
  haveI := normPoissonMeasure_probability c (fun hz => hmass (by rw [hz,mul_zero]))
  haveI : NoAtoms b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : NoAtoms (normPoissonMeasure b) := ⟨fun t => by
    rw [normPoissonMeasure,Measure.smul_apply,smul_eq_mul,measure_singleton,mul_zero]⟩
  exact (genuine_poisson_grid_maximal (cheapPoissonRate n h M)
    (normPoissonMeasure b) (normPoissonMeasure c) score (div_nonneg hB (by positivity))
      hscore τ hε hm hG).trans (cheapPoissonRate_variance_scale hn hh.le hM.le)

#print axioms genuine_cheap_poisson_grid_maximal
end AABFluid
