import AABPoissonGridStopping
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid

theorem poissonRectangleLaw_distinct_clock {X : Type*} [MeasurableSpace X] (r : ℝ≥0)
    (ν : Measure X) [IsProbabilityMeasure ν] (clock : X→ℝ) (hc : Measurable clock)
    [NoAtoms (ν.map clock)] :
    ∀ᵐ s ∂poissonRectangleLaw r ν, Function.Injective (fun i => clock (s.2 i)) := by
  have hset : MeasurableSet {s : PoissonRectangleSample X | Function.Injective (fun i => clock (s.2 i))} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet {x : Fin k→X | Function.Injective (fun i => clock (x i))}
    have he : {x : Fin k→X | Function.Injective (fun i => clock (x i))} =
        ⋂ i : Fin k, ⋂ j : Fin k, {x : Fin k→X | clock (x i) = clock (x j) → i=j} := by
      ext x
      simp [Function.Injective]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i=j
    · simp [hij]
    · have hi : Measurable (fun x : Fin k→X => clock (x i)) := hc.comp (measurable_pi_apply i)
      have hj : Measurable (fun x : Fin k→X => clock (x j)) := hc.comp (measurable_pi_apply j)
      have hne : MeasurableSet {x : Fin k→X | ¬clock (x i) = clock (x j)} :=
        (measurableSet_eq_fun hi hj).compl
      simpa only [hij,imp_false] using hne
  unfold poissonRectangleLaw
  apply Measure.ae_sum_iff.mpr
  intro k
  refine Measure.ae_smul_measure ?_ _
  apply (ae_map_iff (poissonRectangleSigma_inclusion_measurable k).aemeasurable hset).mpr
  exact iid_atomless_clock_strict_order ν clock hc

theorem genuine_poisson_grid_maximal {Y : Type*} [MeasurableSpace Y] [DecidableEq (ℝ×Y)]
    (r : ℝ≥0) (μ : Measure ℝ) (ν : Measure Y) [IsProbabilityMeasure μ] [NoAtoms μ] [IsProbabilityMeasure ν]
    (score : (ℝ×Y) → Finset (ℝ×Y) → ℝ) {B : ℝ} (hB : 0≤B)
    (hscore : ∀ z past, ‖score z past‖≤B) {K : ℕ} (τ : Fin K→ℝ) {ε : ℝ} (hε : 0<ε)
    (hm : ∀ k, Measurable (fun p : (ℝ×Y)×(Fin k→ℝ×Y) =>
      gridRunningPoissonScore r (μ.prod ν) Prod.fst score τ ε p.1
        (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore r (μ.prod ν) Prod.fst
      (gridRunningPoissonScore r (μ.prod ν) Prod.fst score τ ε) k)) :
    ε^2 * (poissonRectangleLaw r (μ.prod ν)).real
      {s | ∃ i : Fin K, ε ≤ ‖strictScoreCentered r (μ.prod ν) Prod.fst score (τ i)
        (strictMarkedHistory Prod.fst s.2 (τ i))‖} ≤ (r:ℝ)*B^2 := by
  classical
  let ξ := μ.prod ν
  let m := poissonRectangleLaw r ξ
  let g := gridRunningPoissonScore r ξ Prod.fst score τ ε
  let Z := poissonTerminalScore r ξ Prod.fst g
  let E : Set (PoissonRectangleSample (ℝ×Y)) := {s | ∃ i : Fin K,
    ε ≤ ‖strictScoreCentered r ξ Prod.fst score (τ i) (strictMarkedHistory Prod.fst s.2 (τ i))‖}
  let F : Set (PoissonRectangleSample (ℝ×Y)) := {s | ε≤‖Z s‖}
  haveI : NoAtoms (ξ.map (Prod.fst : ℝ×Y→ℝ)) := by rw [poisson_product_clock_law]; infer_instance
  haveI : IsProbabilityMeasure m := poissonRectangleLaw_probability r ξ
  have hsub : E ≤ᵐ[m] F := by
    filter_upwards [poissonRectangleLaw_distinct_clock r ξ Prod.fst measurable_fst] with s hs
    intro he
    let I : Finset (Fin K) := Finset.univ.filter (fun i =>
      ε≤‖strictScoreCentered r ξ Prod.fst score (τ i) (strictMarkedHistory Prod.fst s.2 (τ i))‖)
    have hn : (I.image τ).Nonempty := by
      obtain ⟨i,hi⟩ := he
      exact ⟨τ i, Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
    let a := (I.image τ).min' hn
    have ha : a∈I.image τ := Finset.min'_mem _ _
    obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp ha
    have hf : ε≤‖strictScoreCentered r ξ Prod.fst score a (strictMarkedHistory Prod.fst s.2 a)‖ := by
      rw [← hia]
      exact (Finset.mem_filter.mp hi).2
    have hb (j : Fin K) (hj : τ j<a) :
        ‖strictScoreCentered r ξ Prod.fst score (τ j) (strictMarkedHistory Prod.fst s.2 (τ j))‖<ε := by
      by_contra! hic
      have hjm : τ j∈I.image τ := Finset.mem_image.mpr
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hic⟩,rfl⟩
      exact (not_le_of_gt hj) (Finset.min'_le _ _ hjm)
    have hx : Function.Injective s.2 := fun i j h => hs (congrArg Prod.fst h)
    exact gridRunningPoissonScore_terminal_first_crossing r ξ Prod.fst score τ ε s.2 hx a hb ⟨i,hia,hf⟩
  have hg (z past) : ‖g z past‖≤B := by
    unfold g gridRunningPoissonScore
    split
    · exact hscore _ _
    · simpa
  have hT : ε^2*m.real F ≤ (r:ℝ)*B^2 :=
    poissonRectangle_actual_terminal_chebyshev r μ ν g hB hg hm hG ε hε
  have hM : m.real E ≤ m.real F := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact (mul_le_mul_of_nonneg_left hM (sq_nonneg ε)).trans hT

#print axioms genuine_poisson_grid_maximal
end AABFluid
