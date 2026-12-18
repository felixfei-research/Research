import FA1FMarkedExactTransfer
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront

/-- A finite marked test obtained by sampling a real endpoint observable
on the truncated environment and the literal integer front position. -/
def sampleMarkedFamily (N : ℕ) (F : MarkedFamily) {C : ℝ} (hC : 0≤C) (hF : ∀ z, ‖F z‖≤C) :
    FiniteMarkedObs N :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun u=>F u.2 (extendState N u.1)) C (fun u=>(F u.2).norm_coe_le_norm _ |>.trans (hF _))

lemma sampleMarkedFamily_apply (N : ℕ) (F : MarkedFamily) {C : ℝ} (hC : 0≤C)
    (hF : ∀ z, ‖F z‖≤C) (u : FiniteState N) (z : ℤ) :
    sampleMarkedFamily N F hC hF (u,z)=F z (extendState N u) := rfl

lemma sampleMarkedFamily_norm_le (N : ℕ) (F : MarkedFamily) {C : ℝ} (hC : 0≤C)
    (hF : ∀ z, ‖F z‖≤C) : ‖sampleMarkedFamily N F hC hF‖ ≤ C := by
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  exact ((F x.2).norm_coe_le_norm (extendState N x.1)).trans (hF _)

lemma attemptCoefficient_sampledFamily_eq (N : ℕ) (q : ℝ) (F : MarkedFamily)
    {C : ℝ} (hC : 0≤C) (hF : ∀ z, ‖F z‖≤C) (k : ℕ) (t : ℝ) (z : ℤ) :
    attemptCoefficient (finiteInteriorTime N q) q
      (liftMarkedFamily N (sampleMarkedFamily N F hC hF)) k t z =
      attemptCoefficient (finiteInteriorTime N q) q F k t z := by
  induction k generalizing t z with
  | zero =>
    have E : liftMarkedFamily N (sampleMarkedFamily N F hC hF) z ∘ extendState N =
        F z ∘ extendState N := by
      funext u
      rw [Function.comp_apply,liftMarkedFamily_exact,restrict_extend,sampleMarkedFamily_apply,Function.comp_apply]
    simp only [attemptCoefficient,finiteInteriorTime,E]
  | succ k ih =>
    have E (s : ℝ) : attemptCoefficient (finiteInteriorTime N q) q
        (liftMarkedFamily N (sampleMarkedFamily N F hC hF)) k (t-s) =
        attemptCoefficient (finiteInteriorTime N q) q F k (t-s) := funext fun z=>ih (t-s) z
    simp only [attemptCoefficient,E]

theorem finite_exact_attempt_general_test {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (F : MarkedFamily) {C : ℝ}
    (hC : 0≤C) (hF : ∀ z, ‖F z‖≤C) (z : ℤ) (x : State) :
    applyAttemptLaw (finiteInteriorTime N q) q F t z x =
      NormedSpace.exp ℝ (t • fullMarkedGen N q) (sampleMarkedFamily N F hC hF) (restrictState N x,z) := by
  let A := localMarkedGen N q
  let B := boundaryMarkStep N q
  let P : ℝ→End (FiniteMarkedObs N) := fun s=>NormedSpace.exp ℝ (s • A)
  let g := sampleMarkedFamily N F hC hF
  let ev : End (FiniteMarkedObs N) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ (restrictState N x,z)).comp
      (ContinuousLinearMap.apply ℝ (FiniteMarkedObs N) g)
  have hA (s : ℝ) (hs : 0≤s) : ‖P s‖≤1 := localMarkedGen_contract N hq hQ hs
  have hB : ‖B‖≤1 := boundaryMarkStep_norm N hq hQ
  have HS : Summable (fun k => clockIter A B P k t) :=
    (attempt_count_weights_summable t 1).of_norm_bounded
      (fun k=>clockIter_norm_bound A B P zero_le_one hA hB
        (fun s hs=>hA s hs.1) k t ht le_rfl)
  have HT : Summable (fun k => attemptCoefficient (finiteInteriorTime N q) q F k t z) :=
    (attempt_count_weights_summable t C).of_norm_bounded
      (fun k=>attemptCoefficient_bound (finiteInterior_joint_continuous N hq hQ)
        (finiteInteriorTime_norm_le N hq hQ) hq hQ hC _ hF k t ht z)
  have E : NormedSpace.exp ℝ (t • fullMarkedGen N q) =
      Real.exp (-t) • NormedSpace.exp ℝ (t • (A+B)) := by
    rw [marked_gen_clock_split]
    exact clock_exponential_uniformized (A+B) t
  rw [E,clock_exp_ordered_series A B t ht hA hB]
  unfold applyAttemptLaw
  let Ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  change Real.exp (-t)*Ev (∑' k, attemptCoefficient (finiteInteriorTime N q) q F k t z) =
    Real.exp (-t)*ev (∑' k, clockIter A B P k t)
  rw [Ev.map_tsum HT,ev.map_tsum HS]
  congr 1
  apply tsum_congr
  intro k
  change attemptCoefficient (finiteInteriorTime N q) q F k t z x = _
  rw [← attemptCoefficient_sampledFamily_eq N q F hC hF]
  exact finite_attemptCoefficient_operator hq hQ N k t ht g z x

#print axioms finite_exact_attempt_general_test
end FA1FFront
