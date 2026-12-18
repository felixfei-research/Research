import FA1FExactMarkedPoisson
import FA1FMarkedAttemptLaw
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront

def liftMarkedFamily (N : ℕ) (g : FiniteMarkedObs N) (z : ℤ) : FrontObs :=
  liftFiniteObs N (atDisplacement N z g)

lemma liftMarkedFamily_exact (N : ℕ) (g : FiniteMarkedObs N) (z : ℤ) (x : State) :
    liftMarkedFamily N g z x = g (restrictState N x,z) := rfl

lemma boundaryObs_lift_exact (N : ℕ) (q : ℝ) (g : FiniteMarkedObs N) (z : ℤ) (u : FiniteState N) :
    boundaryObs q (liftMarkedFamily N g) z (extendState N u) = boundaryMarkStep N q g (u,z) := by
  rw [boundaryObs_exact]
  simp only [liftMarkedFamily_exact,boundaryMarkStep,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,markedPullback_apply]
  congr 1

lemma finiteInteriorTime_apply_eq (N : ℕ) (q : ℝ) {t : ℝ} (ht : 0≤t)
    (f : FrontObs) (x : State) :
    finiteInteriorTime N q t f x =
      finiteInteriorSemigroup N q t (f ∘ extendState N) (restrictState N x) := by
  change finiteInteriorSemigroup N q (max 0 t) (f ∘ extendState N) (restrictState N x) = _
  rw [max_eq_right ht]

attribute [local irreducible] finiteInteriorTime
set_option maxHeartbeats 600000 in
theorem finite_attemptCoefficient_operator {q : ℝ} (hq : 0≤q) (hQ : q≤1) (N : ℕ) (k : ℕ)
    (t : ℝ) (ht : 0≤t) (g : FiniteMarkedObs N) (z : ℤ) (x : State) :
    attemptCoefficient (finiteInteriorTime N q) q (liftMarkedFamily N g) k t z x =
      clockIter (localMarkedGen N q) (boundaryMarkStep N q)
        (fun s=>NormedSpace.exp ℝ (s • localMarkedGen N q)) k t g (restrictState N x,z) := by
  let A := localMarkedGen N q
  let B := boundaryMarkStep N q
  let P : ℝ→End (FiniteMarkedObs N) := fun s=>NormedSpace.exp ℝ (s • A)
  induction k generalizing t z x with
  | zero =>
    change finiteInteriorTime N q t (liftMarkedFamily N g z) x = P t g (restrictState N x,z)
    rw [finiteInteriorTime_apply_eq N q ht]
    have H : liftMarkedFamily N g z ∘ extendState N = atDisplacement N z g := by
      funext u
      rw [Function.comp_apply,liftMarkedFamily_exact,restrict_extend,atDisplacement_apply]
    rw [H,← localMarkedExp_atDisplacement N q t z g]
    rfl
  | succ k ih =>
    let ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    let Ev : End (FiniteMarkedObs N) →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ (restrictState N x,z)).comp
        (ContinuousLinearMap.apply ℝ (FiniteMarkedObs N) g)
    let F (s : ℝ) := finiteInteriorTime N q s
      (boundaryObs q (attemptCoefficient (finiteInteriorTime N q) q (liftMarkedFamily N g) k (t-s)) z)
    let G (s : ℝ) := NormedSpace.exp ℝ (s • A)*B*(clockIter A B P k (t-s))
    have hF : Continuous F := by
      have H : Continuous (fun s : ℝ => boundaryObs q
          (attemptCoefficient (finiteInteriorTime N q) q (liftMarkedFamily N g) k (t-s)) z) :=
        boundaryObs_continuous_family q _ (fun j=>
          (attemptCoefficient_continuous _ (finiteInterior_joint_continuous N hq hQ) q _ k j).comp
           ((continuous_const : Continuous (fun _ : ℝ=>t)).sub continuous_id)) z
      have HC : Continuous (fun p : ℝ × FrontObs=>finiteInteriorTime N q p.1 p.2) :=
        finiteInterior_joint_continuous N hq hQ
      simpa only [F,Function.comp_def] using HC.comp
        ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk H)
    have hG : Continuous G := ((genericExpCont A).mul (continuous_const (y:=B))).mul
      ((clockIter_continuous A B (genericExpCont A) k).comp
        ((continuous_const : Continuous (fun _ : ℝ=>t)).sub continuous_id))
    change ev (∫ s in 0..t,F s) = Ev (∫ s in 0..t,G s)
    rw [← ev.intervalIntegral_comp_comm (hF.intervalIntegrable (μ:=volume) 0 t),
      ← Ev.intervalIntegral_comp_comm (hG.intervalIntegrable (μ:=volume) 0 t)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    let W := clockIter A B P k (t-s) g
    have E (r : ℤ) : attemptCoefficient (finiteInteriorTime N q) q (liftMarkedFamily N g) k (t-s) r =
        liftMarkedFamily N W r := by
      ext y
      exact ih (t-s) (sub_nonneg.mpr hs.2) r y
    change F s x=G s g (restrictState N x,z)
    dsimp only [F,G]
    rw [finiteInteriorTime_apply_eq N q hs.1]
    rw [funext E]
    have H : boundaryObs q (liftMarkedFamily N W) z ∘ extendState N =
        atDisplacement N z (B W) := by
      funext u
      exact boundaryObs_lift_exact N q W z u
    rw [H,← localMarkedExp_atDisplacement N q s z (B W)]
    simp only [ContinuousLinearMap.mul_apply,atDisplacement_apply,W,A,B]

lemma lift_finite_lower_test (N : ℕ) (r : ℝ) :
    liftMarkedFamily N (finiteMarkedLowerTest N r) = lowerDisplacementTest r := by
  funext z
  ext x
  rw [liftMarkedFamily_exact]
  change (if (z:ℝ)≤r then (1:ℝ) else 0) =
    (if (z:ℝ)≤r then (1:FrontObs) else 0) x
  split <;> rfl


theorem finite_exact_attempt_lower_tail {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (r : ℝ) (x : State) :
    applyAttemptLaw (finiteInteriorTime N q) q (lowerDisplacementTest r) t 0 x =
      finitePhysicalFrontLowerTail N q t r (restrictState N x) := by
  let A := localMarkedGen N q
  let B := boundaryMarkStep N q
  let P : ℝ→End (FiniteMarkedObs N) := fun s=>NormedSpace.exp ℝ (s • A)
  let g := finiteMarkedLowerTest N r
  let ev : (End (FiniteMarkedObs N)) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ (restrictState N x,0)).comp
      (ContinuousLinearMap.apply ℝ (FiniteMarkedObs N) g)
  have hA (s : ℝ) (hs : 0≤s) : ‖P s‖≤1 := localMarkedGen_contract N hq hQ hs
  have hB : ‖B‖≤1 := boundaryMarkStep_norm N hq hQ
  have HS : Summable (fun k => clockIter A B P k t) :=
    (attempt_count_weights_summable t 1).of_norm_bounded
      (fun k=>clockIter_norm_bound A B P zero_le_one hA hB
        (fun s hs=>hA s hs.1) k t ht le_rfl)
  have HT : Summable (fun k => attemptCoefficient (finiteInteriorTime N q) q
      (liftMarkedFamily N g) k t 0) := by
    have hG (j : ℤ) : ‖liftMarkedFamily N g j‖≤‖g‖ := by
      apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).2
      exact fun x=>g.norm_coe_le_norm (restrictState N x,j)
    exact (attempt_count_weights_summable t ‖g‖).of_norm_bounded
      (fun k=>attemptCoefficient_bound (finiteInterior_joint_continuous N hq hQ)
        (finiteInteriorTime_norm_le N hq hQ) hq hQ (norm_nonneg g) _ hG k t ht 0)
  rw [← fullMarkedExp_lower_event]
  have E : NormedSpace.exp ℝ (t • fullMarkedGen N q) =
      Real.exp (-t) • NormedSpace.exp ℝ (t • (A+B)) := by
    rw [marked_gen_clock_split]
    exact clock_exponential_uniformized (A+B) t
  rw [E,clock_exp_ordered_series A B t ht hA hB]
  rw [← lift_finite_lower_test N r]
  unfold applyAttemptLaw
  let Ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  change Real.exp (-t)*Ev (∑' k, attemptCoefficient (finiteInteriorTime N q) q
      (liftMarkedFamily N g) k t 0) = Real.exp (-t)*ev (∑' k, clockIter A B P k t)
  rw [Ev.map_tsum HT,ev.map_tsum HS]
  congr 1
  exact tsum_congr fun k=>finite_attemptCoefficient_operator hq hQ N k t ht g 0 x

/-- Paper Lemma 1, right front. All starting environments are allowed.
The lower-tail event is that the physical marked displacement is ≤ b t,
with the actual rate-one attempts and true pinned FA local dynamics. -/
theorem actual_right_front_uniform_ballistic_lower_tail {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ b c C : ℝ, 0<b ∧ 0<c ∧ 0<C ∧
      ∀ t≥0, ∀ x : State,
        trueMarkedLowerTail hq.le hQ.le t (b*t) x ≤ C*Real.exp (-c*t) := by
  obtain ⟨b,c,C,hb,hc,hC,H⟩ := finite_physical_front_ballistic_lower_tail hq hQ
  refine ⟨b,c,C,hb,hc,hC,fun t ht x=>?_⟩
  apply le_of_tendsto (trueMarkedLowerTail_limit hq.le hQ.le t ht (b*t) x)
  filter_upwards [H] with N hN
  rw [finite_exact_attempt_lower_tail hq.le hQ.le N t ht]
  exact hN t ht (restrictState N x)

#print axioms actual_right_front_uniform_ballistic_lower_tail

end FA1FFront
