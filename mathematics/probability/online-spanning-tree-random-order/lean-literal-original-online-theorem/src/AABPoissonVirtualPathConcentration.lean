import AABPoissonVirtualPath
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem actualPoissonVirtual_centered_eq_error {n K : ℕ} (A : PoissonVirtualRule n)
    (i : Fin K) (r : ℝ≥0) (ν : Measure (CheapPhysicalOffer n))
    {k : ℕ} (x : Fin k→CheapPhysicalOffer n) (hx : Function.Injective (fun j => (x j).1))
    (a : ℝ) :
    strictScoreCentered r ν Prod.fst (poissonCoordinateScore A i) a (strictMarkedHistory Prod.fst x a) =
      virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst x a)) K i -
        virtualState (initialPartition n) K i -
        strictScoreCompensator r ν Prod.fst (poissonCoordinateScore A i) a
          (strictMarkedHistory Prod.fst x a) := by
  have hI : Set.InjOn (Prod.fst : CheapPhysicalOffer n→ℝ)
      (strictMarkedHistory Prod.fst x a : Set (CheapPhysicalOffer n)) := by
    intro y hy z hz h
    obtain ⟨j,_,rfl⟩ := (Finset.mem_image.mp hy)
    obtain ⟨l,_,rfl⟩ := (Finset.mem_image.mp hz)
    exact congrArg x (hx h)
  unfold strictScoreCentered strictScoreSum
  rw [actual_poisson_virtual_path_telescope A i _ hI]

theorem cheapPhysicalClockFirstLaw_noAtoms {n : ℕ} (hn : 2≤n) {h M : ℝ}
    (hh : 0<h) (hM : 0<M) : NoAtoms ((cheapPhysicalClockFirstLaw n h M).map Prod.fst) := by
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
  haveI := normPoissonMeasure_probability c (fun hz => hmass (by rw [hz,mul_zero]))
  haveI : NoAtoms b := by dsimp [b,poissonRawTime]; infer_instance
  haveI : NoAtoms (normPoissonMeasure b) := ⟨fun t => by
    rw [normPoissonMeasure,Measure.smul_apply,smul_eq_mul,measure_singleton,mul_zero]⟩
  unfold cheapPhysicalClockFirstLaw
  rw [poisson_product_clock_law]
  infer_instance

theorem cheapPhysicalClockFirstLaw_probability {n : ℕ} (hn : 2≤n) {h M : ℝ}
    (hh : 0<h) (hM : 0<M) : IsProbabilityMeasure (cheapPhysicalClockFirstLaw n h M) := by
  haveI := cheapPoissonPointLaw_probability hn hh hM
  have H := cheapPoisson_clock_first_probability n hh.le hM.le
  constructor
  change ((normPoissonMeasure (poissonRawTime h)).prod (normPoissonMeasure (poissonRawLabelPrice n M))) Set.univ = 1
  rw [← H.map_eq,Measure.map_apply H.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- Physical time and original marks: a bound for the actual virtual process, on every finite grid. -/
theorem actualPoissonVirtual_coordinate_grid_error {n K : ℕ} (hn : 2≤n) (hK : 1≤K) {h M : ℝ}
    (hh : 0<h) (hM : 0<M) (A : PoissonVirtualRule n) (i : Fin K)
    {J : ℕ} (τ : Fin J→ℝ) {ε : ℝ} (hε : 0<ε)
    (hm : ∀ k, Measurable (fun p : CheapPhysicalOffer n × (Fin k → CheapPhysicalOffer n) =>
      gridRunningPoissonScore (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
        Prod.fst (poissonCoordinateScore A i) τ ε p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore (cheapPoissonRate n h M)
      (cheapPhysicalClockFirstLaw n h M) Prod.fst
      (gridRunningPoissonScore (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
        Prod.fst (poissonCoordinateScore A i) τ ε) k)) :
    ε^2 * (poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)).real
      {s | ∃ j : Fin J, ε ≤ ‖
        virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 (τ j))) K i -
        virtualState (initialPartition n) K i -
        strictScoreCompensator (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)
          Prod.fst (poissonCoordinateScore A i) (τ j) (strictMarkedHistory Prod.fst s.2 (τ j))‖}
      ≤ 2*h*M/n := by
  let ξ := cheapPhysicalClockFirstLaw n h M
  let r := cheapPoissonRate n h M
  let m := poissonRectangleLaw r ξ
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  haveI := cheapPhysicalClockFirstLaw_noAtoms hn hh hM
  haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability r ξ
  have H := genuine_cheap_poisson_grid_maximal hn hh hM (B:=2) (by norm_num)
    (poissonCoordinateScore A i) (poisson_coordinate_score_norm (by omega) hK A i) τ hε hm hG
  have hS : (fun s : PoissonRectangleSample (CheapPhysicalOffer n) => ∃ j : Fin J, ε ≤ ‖
        virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 (τ j))) K i -
        virtualState (initialPartition n) K i -
        strictScoreCompensator r ξ Prod.fst (poissonCoordinateScore A i) (τ j)
          (strictMarkedHistory Prod.fst s.2 (τ j))‖)
    =ᵐ[m] (fun s => ∃ j : Fin J, ε ≤ ‖strictScoreCentered r ξ Prod.fst (poissonCoordinateScore A i)
        (τ j) (strictMarkedHistory Prod.fst s.2 (τ j))‖) := by
    filter_upwards [poissonRectangleLaw_distinct_clock r ξ Prod.fst measurable_fst] with s hs
    congr 1
    ext j
    rw [actualPoissonVirtual_centered_eq_error A i r ξ s.2 hs (τ j)]
  rw [show (2*h*M/n:ℝ) = h*M*2^2/(2*n) by ring]
  have he : m {s | ∃ j : Fin J, ε ≤ ‖
        virtualState (actualPoissonVirtualReplay K A (strictMarkedHistory Prod.fst s.2 (τ j))) K i -
        virtualState (initialPartition n) K i -
        strictScoreCompensator r ξ Prod.fst (poissonCoordinateScore A i) (τ j)
          (strictMarkedHistory Prod.fst s.2 (τ j))‖} =
      m {s | ∃ j : Fin J, ε ≤ ‖strictScoreCentered r ξ Prod.fst (poissonCoordinateScore A i)
        (τ j) (strictMarkedHistory Prod.fst s.2 (τ j))‖} := measure_congr (by
    filter_upwards [hS] with s hs
    exact hs)
  exact (show ε^2 * _ ≤ h*M*2^2/(2*n) from by
    change ε^2 * (m _).toReal ≤ _
    rw [he]
    exact H)

#print axioms actualPoissonVirtual_coordinate_grid_error
end AABFluid
