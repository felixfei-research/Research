import FA1FFiniteTiltDuhamel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter MeasureTheory
open scoped Topology BigOperators Interval
noncomputable section
namespace FA1FFront

def liftFiniteObsLinear (N : ℕ) : Obs N →ₗ[ℝ] FrontContinuumObs where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨f ∘ restrictState N,continuous_of_discreteTopology.comp
      (continuous_pi (fun i=>(continuous_apply i.val)))⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

def liftFiniteObs (N : ℕ) : Obs N →L[ℝ] FrontContinuumObs :=
  (liftFiniteObsLinear N).mkContinuous 1 (fun f=>by
    rw [one_mul]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    exact norm_le_pi_norm f (restrictState N x))

lemma finiteFrontTime_continuous (N : ℕ) (q : ℝ) (f : FrontContinuumObs) :
    Continuous (fun t : ℝ => liftFiniteObs N
      (finiteFrontSemigroup N q (max 0 t) (f ∘ extendState N))) :=
  (liftFiniteObs N).continuous.comp <|
    (ContinuousLinearMap.apply ℝ (Obs N) (f ∘ extendState N)).continuous.comp <|
      (finite_semigroup_cont N (frontGenMap N q)).comp (continuous_const.max continuous_id)

def finiteFrontTime (N : ℕ) (q t : ℝ) (f : FrontContinuumObs) : FrontContinuumObs :=
  liftFiniteObs N (finiteFrontSemigroup N q (max 0 t) (f ∘ extendState N))

lemma finiteFrontTime_nonneg (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : finiteFrontTime N q t f=liftedFrontOperator N hq hQ ht f := by
  ext x
  change finiteFrontSemigroup N q (max 0 t) (f ∘ extendState N) (restrictState N x) =
    finiteFrontSemigroup N q t (f ∘ extendState N) (restrictState N x)
  rw [max_eq_right ht]

theorem finite_front_time_norm_integral_tendsto {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    Tendsto (fun N=>∫ s in 0..t,‖finiteFrontTime N q s f-actualFrontTime hq hQ s f‖) atTop (𝓝 0) := by
  have HH := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ)) (μ:=volume) (a:=0) (b:=t) (f:=fun _=> (0:ℝ))
    (F:=fun N s=>‖finiteFrontTime N q s f-actualFrontTime hq hQ s f‖)
    (fun _=>2*‖f‖)
    (Eventually.of_forall (fun N => ((finiteFrontTime_continuous N q f).sub
      (actual_front_time_continuous hq hQ f)).norm.measurable.aestronglyMeasurable))
    ?_ (intervalIntegrable_const) ?_
  · simpa using HH
  · exact Eventually.of_forall (fun N => Eventually.of_forall (fun s hs=>by
      rw [Set.uIoc_of_le ht] at hs
      change ‖‖finiteFrontTime N q s f - actualFrontTime hq hQ s f‖‖ ≤ 2 * ‖f‖
      rw [finiteFrontTime_nonneg N hq hQ hs.1.le,actualFrontTime_nonneg hq hQ hs.1.le]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add (liftedFrontLinear_norm N hq hQ hs.1.le f)
        (actual_markov_norm_le hq hQ hs.1.le f)).trans_eq (by ring))))
  · exact Eventually.of_forall (fun s hs=>by
      rw [Set.uIoc_of_le ht] at hs
      simp_rw [finiteFrontTime_nonneg _ hq hQ hs.1.le,actualFrontTime_nonneg hq hQ hs.1.le]
      exact tendsto_iff_norm_sub_tendsto_zero.mp (actualFrontOperator_tendsto hq hQ hs.1.le f))

def finiteDriftIntegral (N : ℕ) (q t : ℝ) (u : FiniteState N) : ℝ :=
  ∫ s in 0..t,finiteFrontSemigroup N q s (finiteDrift N q) u

theorem finite_drift_integral_uniform_eventual {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N in atTop, ∀ x : State,
      |finiteDriftIntegral N q t (restrictState N x)-expectedFrontAdvance hq hQ t x|<ε := by
  filter_upwards [(finite_front_time_norm_integral_tendsto hq hQ ht (driftObs q)).eventually_lt_const hε]
    with N hN x
  unfold finiteDriftIntegral expectedFrontAdvance
  have Hf (s : ℝ) (hs : s∈Set.uIcc 0 t) :
      finiteFrontSemigroup N q s (finiteDrift N q) (restrictState N x) =
        finiteFrontTime N q s (driftObs q) x := by
    have hp : 0≤s := (Set.uIcc_of_le ht ▸ hs).1
    rw [finiteFrontTime_nonneg N hq hQ hp]
    rfl
  rw [intervalIntegral.integral_congr Hf]
  rw [← intervalIntegral.integral_sub (f := fun s => finiteFrontTime N q s (driftObs q) x) (g := fun s => frontTimeEval hq hQ s (driftObs q) x)
    (((BoundedContinuousFunction.continuous_eval_const (x:=x)).comp (finiteFrontTime_continuous N q
      (driftObs q))).intervalIntegrable 0 t)
    ((frontTimeEval_continuous hq hQ (driftObs q) x).intervalIntegrable 0 t)]
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_abs_integral_norm).trans_lt
  have H0 : 0≤∫ s in 0..t,‖finiteFrontTime N q s (driftObs q) x -
      frontTimeEval hq hQ s (driftObs q) x‖ :=
    intervalIntegral.integral_nonneg ht (fun _ _=>norm_nonneg _)
  rw [abs_of_nonneg H0]
  refine (intervalIntegral.integral_mono_on ht ?_ ?_ (fun s _=>?_)).trans_lt hN
  · exact (((BoundedContinuousFunction.continuous_eval_const (x:=x)).comp
      (finiteFrontTime_continuous N q (driftObs q))).sub
      (frontTimeEval_continuous hq hQ (driftObs q) x)).norm.intervalIntegrable _ _
  · exact ((finiteFrontTime_continuous N q (driftObs q)).sub
      (actual_front_time_continuous hq hQ (driftObs q))).norm.intervalIntegrable _ _
  · exact (finiteFrontTime N q s (driftObs q)-actualFrontTime hq hQ s (driftObs q)).norm_coe_le_norm x

/-- A fixed positive time block and a genuine negative tilt contract the
physical marked front for every sufficiently large finite prefix, uniformly
in all its starting environments. -/
theorem finite_physical_front_block_contraction {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ T : ℝ, 0<T ∧ ∃ lam : ℝ, 0<lam ∧ lam≤1 ∧ ∃ r : ℝ, 0<r ∧ r<1 ∧
      ∀ᶠ N in atTop, ∀ u : FiniteState N, finiteTiltSemigroup N q (-lam) T (fun _=>1) u≤r := by
  obtain ⟨b,hb,T,hT,HT⟩ := actual_uniform_expected_front_advance hq hQ
  let B := b*T/2
  have hB : 0<B := by positivity
  let D := T*Real.exp (2*T)*(1+4*T)
  have hD : 0<D := by dsimp [D]; positivity
  let lam := min 1 (min (B/(2*D)) (1/B))
  have hlam : 0<lam := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hlam1 : lam≤1 := min_le_left _ _
  have hlamD : lam*D≤B/2 := by
    have H := (min_le_right (1:ℝ) _).trans (min_le_left (B/(2*D)) (1/B))
    have H' := (le_div_iff₀ (show 0<2*D by positivity)).mp H
    change lam*(2*D)≤B at H'
    nlinarith only [H']
  have hlamB : lam*B≤1 := (le_div_iff₀ hB).mp
    ((min_le_right (1:ℝ) _).trans (min_le_right (B/(2*D)) (1/B)))
  let r := 1-lam*B/2
  have hr : 0<r := by dsimp [r]; linarith only [hlamB]
  have hr' : r<1 := sub_lt_self _ (by positivity)
  refine ⟨T,hT,lam,hlam,hlam1,r,hr,hr',?_⟩
  filter_upwards [finite_drift_integral_uniform_eventual hq.le hQ.le hT.le hB] with N HN u
  have H := HN (extendState N u)
  rw [restrict_extend] at H
  have HM := HT T le_rfl (extendState N u)
  have HB : B ≤ finiteDriftIntegral N q T u := by
    have H' := (abs_lt.mp H).1
    dsimp [B] at *
    linarith only [H',HM]
  have Hexp := (abs_le.mp (finiteTilt_first_moment_expansion N hq.le hQ.le
    (lam:=-lam) (by simpa only [abs_neg,abs_of_nonneg hlam.le] using hlam1) hT.le u)).2
  rw [abs_neg,abs_of_nonneg hlam.le] at Hexp
  change finiteTiltSemigroup N q (-lam) T (fun _=>1) u-1-(-lam)*finiteDriftIntegral N q T u ≤ D*lam^2 at Hexp
  change _≤1-lam*B/2
  nlinarith only [Hexp,mul_le_mul_of_nonneg_left HB hlam.le,
    mul_le_mul_of_nonneg_left hlamD hlam.le]

#print axioms finite_physical_front_block_contraction
end FA1FFront
