import AABPoissonLawMoments
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1000000

def poissonTerminalScore {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) (clock : X → ℝ) (score : X→Finset X→ℝ)
    (s : PoissonRectangleSample X) : ℝ :=
  (∑ i : Fin s.1, score (s.2 i) (strictMarkedHistory clock s.2 (clock (s.2 i)))) -
    (r:ℝ)*∫ z, score z (strictMarkedHistory clock s.2 (clock z)) ∂ν

theorem poisson_terminal_score_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ) (score : X→Finset X→ℝ)
    (h : ∀ k, Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (poissonTerminalScore r ν clock score) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((fun x : Fin k→X => poissonTerminalScore r ν clock score ⟨k,x⟩) ⁻¹' s)
  suffices hp : Measurable (fun x : Fin k→X => poissonTerminalScore r ν clock score ⟨k,x⟩) from hp hs
  unfold poissonTerminalScore
  dsimp only
  refine Measurable.sub (Finset.measurable_sum _ (fun i _ => ?_)) (measurable_const.mul ?_)
  · have hp : Measurable (fun x : Fin k→X => (x i,x)) := (measurable_pi_apply i).prodMk measurable_id
    exact (h k).comp hp
  · exact ((h k).stronglyMeasurable.integral_prod_left).measurable

theorem poisson_terminal_score_bound {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (clock : X → ℝ) (score : X→Finset X→ℝ)
    {B : ℝ} (hB : 0≤B) (hscore : ∀ z past, ‖score z past‖≤B)
    (k : ℕ) (x : Fin k→X) :
    ‖poissonTerminalScore r ν clock score ⟨k,x⟩‖ ≤ B*(1+(r:ℝ))*((k:ℝ)+1) := by
  unfold poissonTerminalScore
  dsimp only
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ i : Fin k,score (x i) (strictMarkedHistory clock x (clock (x i)))‖≤(k:ℝ)*B :=
    (norm_sum_le _ _).trans (by simpa using
      (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hscore (x i) (strictMarkedHistory clock x (clock (x i))))))
  have hint : ‖∫ z,score z (strictMarkedHistory clock x (clock z)) ∂ν‖≤B := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const
      (ae_of_all ν (fun z => hscore z (strictMarkedHistory clock x (clock z))))
  rw [norm_mul,Real.norm_of_nonneg r.coe_nonneg]
  refine (add_le_add hsum (mul_le_mul_of_nonneg_left hint r.coe_nonneg)).trans ?_
  have H : 0≤B*(1+(r:ℝ)*(k:ℝ)) := by positivity
  nlinarith only [H]

theorem poissonRectangle_actual_terminal_chebyshev {Y : Type*} [MeasurableSpace Y] [DecidableEq (ℝ×Y)]
    (r : ℝ≥0) (μ : Measure ℝ) (ν : Measure Y) [IsProbabilityMeasure μ] [NoAtoms μ] [IsProbabilityMeasure ν]
    (score : (ℝ×Y) → Finset (ℝ×Y) → ℝ) {B : ℝ} (hB : 0≤B)
    (hscore : ∀ z past, ‖score z past‖≤B)
    (hm : ∀ k, Measurable (fun p : (ℝ×Y)×(Fin k→ℝ×Y) =>
      score p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore r (μ.prod ν) Prod.fst score k))
    (ε : ℝ) (hε : 0<ε) :
    ε^2 * (poissonRectangleLaw r (μ.prod ν)).real
      {s | ε ≤ ‖poissonTerminalScore r (μ.prod ν) Prod.fst score s‖} ≤ (r:ℝ)*B^2 := by
  let ξ := μ.prod ν
  let m := poissonRectangleLaw r ξ
  let Z := poissonTerminalScore r ξ Prod.fst score
  have hZ : Measurable Z := poisson_terminal_score_measurable r ξ Prod.fst score hm
  have hI : Integrable (fun s => Z s ^ 2) m := by
    apply poissonRectangleLaw_integrable_of_quadratic r ξ _ (hZ.pow_const 2) (sq_nonneg (B*(1+(r:ℝ))))
    intro k x
    rw [norm_pow,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (poisson_terminal_score_bound r ξ Prod.fst score hB hscore k x) _
  have hE := poissonRectangleLaw_expectation r ξ (fun s => Z s^2) (hZ.pow_const 2) hI
  have hEP : (∫ s,Z s^2 ∂m) ≤ (r:ℝ)*B^2 := by
    rw [hE]
    exact genuine_poisson_predictable_score_variance_le r μ ν score hB hscore hm hG
  have hset : {s | ε ≤ ‖Z s‖} = {s | ε^2 ≤ Z s^2} := by
    ext s
    simp only [Set.mem_setOf_eq,← sq_abs (Z s),Real.norm_eq_abs]
    constructor
    · intro H
      exact pow_le_pow_left₀ hε.le H _
    · intro H
      by_contra! hlt
      nlinarith [abs_nonneg (Z s),mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg hε (abs_nonneg (Z s)))]
  change ε^2 * m.real {s | ε≤‖Z s‖} ≤ _
  rw [hset]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all m (fun s => sq_nonneg (Z s))) hI (ε^2)).trans hEP

#print axioms poissonRectangle_actual_terminal_chebyshev
end AABFluid
