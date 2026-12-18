import FA1FInteriorAttemptClock
import FA1FInteriorOnlyTime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront

abbrev FrontObs := FrontContinuumObs
abbrev InteriorFlow := ℝ → FrontObs → FrontObs
abbrev MarkedFamily := ℤ → FrontObs

lemma pushAttemptObs_linear_sub (f g : FrontObs) :
    pushAttemptObs f - pushAttemptObs g = pushAttemptObs (f-g) := by ext x; rfl

lemma pushAttemptObs_norm (f : FrontObs) : ‖pushAttemptObs f‖≤‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
  intro x
  exact f.norm_coe_le_norm (push x)

lemma pushAttemptObs_continuous : Continuous pushAttemptObs := by
  refine (show LipschitzWith 1 pushAttemptObs from LipschitzWith.of_dist_le_mul ?_).continuous
  intro f g
  simpa only [dist_eq_norm, NNReal.coe_one,one_mul,pushAttemptObs_linear_sub]
    using pushAttemptObs_norm (f-g)

lemma popAttemptObs_continuous : Continuous (Function.uncurry popAttemptObs) := by
  refine (show LipschitzWith 1 (Function.uncurry popAttemptObs) from
    LipschitzWith.of_dist_le_mul ?_).continuous
  intro f g
  have H (x : State) : ‖popAttemptObs f.1 f.2 x-popAttemptObs g.1 g.2 x‖ ≤ dist f g := by
    rw [Prod.dist_eq]
    by_cases h : x 0
    · change ‖(if x 0 then f.2 (pop x) else f.1 x)-(if x 0 then g.2 (pop x) else g.1 x)‖≤_
      rw [if_pos h,if_pos h]
      exact ((f.2-g.2).norm_coe_le_norm (pop x)).trans ((dist_eq_norm f.2 g.2).symm ▸ le_max_right _ _)
    · change ‖(if x 0 then f.2 (pop x) else f.1 x)-(if x 0 then g.2 (pop x) else g.1 x)‖≤_
      rw [if_neg h,if_neg h]
      exact ((f.1-g.1).norm_coe_le_norm x).trans ((dist_eq_norm f.1 g.1).symm ▸ le_max_left _ _)
  simp only [NNReal.coe_one,one_mul,Function.uncurry,dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  exact fun x => dist_eq_norm f g ▸ H x

lemma boundaryObs_continuous_family {Y : Type*} [TopologicalSpace Y] (q : ℝ)
    (F : Y → MarkedFamily) (hF : ∀ z, Continuous (fun y => F y z)) (z : ℤ) :
    Continuous (fun y => boundaryObs q (F y) z) :=
  (continuous_const.smul (pushAttemptObs_continuous.comp (hF (z+1)))).add
    (continuous_const.smul (popAttemptObs_continuous.comp ((hF z).prodMk (hF (z-1)))))

lemma actualInteriorTime_joint_continuous {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    Continuous (Function.uncurry (actualInteriorTime hq hQ)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,HD⟩ := Metric.continuousAt_iff.mp
    ((actual_interior_time_continuous hq hQ p.2).continuousAt (x:=p.1)) (ε/2) (by positivity)
  refine ⟨min δ (ε/2), lt_min hd (by positivity),?_⟩
  intro p' hp
  rw [Prod.dist_eq] at hp
  have h1 : dist p'.1 p.1<δ := (le_max_left _ _).trans_lt ((lt_min_iff.mp hp).1)
  have h2 : dist p'.2 p.2<ε/2 := (le_max_right _ _).trans_lt ((lt_min_iff.mp hp).2)
  have H : dist (actualInteriorTime hq hQ p'.1 p'.2) (actualInteriorTime hq hQ p'.1 p.2) ≤
      dist p'.2 p.2 := by
    simp only [dist_eq_norm,actualInteriorTime,← actual_interior_markov_sub]
    exact actual_interior_markov_norm_le hq hQ _ _
  have H' := dist_triangle (actualInteriorTime hq hQ p'.1 p'.2)
    (actualInteriorTime hq hQ p'.1 p.2) (actualInteriorTime hq hQ p.1 p.2)
  change dist (actualInteriorTime hq hQ p'.1 p'.2) (actualInteriorTime hq hQ p.1 p.2) < ε
  linarith only [H,H',h2,HD h1]

/-- Ordered-time coefficient of the rate-one attempt clock, with its
survival factor e⁻ᵗ omitted. Count k includes failed pops. -/
def attemptCoefficient (P : InteriorFlow) (q : ℝ) (f : MarkedFamily) :
    ℕ → ℝ → MarkedFamily
  | 0, t, z => P t (f z)
  | k+1, t, z => ∫ s in 0..t,
      P s (boundaryObs q (attemptCoefficient P q f k (t-s)) z)

lemma attemptCoefficient_continuous (P : InteriorFlow) (hP : Continuous (Function.uncurry P))
    (q : ℝ) (f : MarkedFamily) (k : ℕ) (z : ℤ) :
    Continuous (fun t=>attemptCoefficient P q f k t z) := by
  induction k generalizing z with
  | zero => exact hP.comp (continuous_id.prodMk continuous_const)
  | succ k ih =>
    have HT : Continuous (fun p : ℝ × ℝ => p.1-p.2) := continuous_fst.sub continuous_snd
    have HC : Continuous (fun p : ℝ × ℝ => boundaryObs q (attemptCoefficient P q f k (p.1-p.2)) z) :=
      boundaryObs_continuous_family q _ (fun z=> (ih z).comp HT) z
    have HP : Continuous (fun p : ℝ × ℝ =>
        P p.2 (boundaryObs q (attemptCoefficient P q f k (p.1-p.2)) z)) :=
      hP.comp (continuous_snd.prodMk HC)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous HP continuous_id


lemma attemptCoefficient_bound {P : InteriorFlow}
    (_hP : Continuous (Function.uncurry P)) (hNorm : ∀ t≥0, ∀ f, ‖P t f‖≤‖f‖)
    {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C) (f : MarkedFamily)
    (hf : ∀ z, ‖f z‖≤C) (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    ‖attemptCoefficient P q f k t z‖≤C*t^k/(k.factorial:ℝ) := by
  induction k generalizing t z with
  | zero => simpa [attemptCoefficient] using (hNorm t ht (f z)).trans (hf z)
  | succ k ih =>
    let B := fun s : ℝ => C*(t-s)^k/(k.factorial:ℝ)
    have H (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
        ‖P s (boundaryObs q (attemptCoefficient P q f k (t-s)) z)‖≤B s := by
      rw [Set.uIoc_of_le ht] at hs
      have hB : 0 ≤ B s := div_nonneg
        (mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hs.2) _)) (by positivity)
      exact (hNorm s hs.1.le _).trans (boundaryObs_norm_le hq hQ hB _
        (fun j=>ih (t-s) (sub_nonneg.mpr hs.2) j) z)
    unfold attemptCoefficient
    have HC : Continuous B := by unfold B; fun_prop
    apply (intervalIntegral.norm_integral_le_of_norm_le ht ?_ (HC.intervalIntegrable 0 t)).trans_eq
    · dsimp [B]
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k),sub_self,sub_zero,integral_pow]
      simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
      ring
    · exact Eventually.of_forall (fun s hs => H s (Set.uIoc_of_le ht ▸ hs))

lemma attemptCoefficient_positive {P : InteriorFlow}
    (hP : Continuous (Function.uncurry P))
    (hPos : ∀ t≥0, ∀ f : FrontObs, (∀ x,0≤f x) → ∀ x,0≤P t f x)
    {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : MarkedFamily)
    (hf : ∀ z x, 0≤f z x) (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) (x : State) :
    0≤attemptCoefficient P q f k t z x := by
  induction k generalizing t z x with
  | zero => exact hPos t ht (f z) (hf _) x
  | succ k ih =>
    unfold attemptCoefficient
    let ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    let F := fun s => P s (boundaryObs q (attemptCoefficient P q f k (t-s)) z)
    have HC : Continuous F := by
      refine hP.comp ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk ?_)
      refine boundaryObs_continuous_family q (fun s : ℝ=>attemptCoefficient P q _ k (t-s)) (fun j =>
        (attemptCoefficient_continuous P hP q f k j).comp ((continuous_const : Continuous (fun _ : ℝ => t)).sub continuous_id)) z
    change 0≤ev (∫ s in 0..t, F s)
    rw [← ev.intervalIntegral_comp_comm (HC.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact hPos s hs.1 _ (boundaryObs_nonneg hq hQ _ (fun j y =>
      ih (t-s) (sub_nonneg.mpr hs.2) j y) z) x

lemma attemptCoefficient_one {P : InteriorFlow}
    (hP : Continuous (Function.uncurry P))
    (hOne : ∀ t≥0, P t 1=1)
    (q : ℝ) (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) (x : State)
    (hScal : ∀ t≥0, ∀ (c : ℝ) (f : FrontObs), P t (c • f)=c • P t f) :
    attemptCoefficient P q (fun _=>1) k t z x=t^k/(k.factorial:ℝ) := by
  induction k generalizing t z x with
  | zero => simp [attemptCoefficient,hOne t ht]
  | succ k ih =>
    unfold attemptCoefficient
    let ev : FrontObs →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    let F := fun s => P s (boundaryObs q (attemptCoefficient P q (fun _=>1) k (t-s)) z)
    have HC : Continuous F := by
      refine hP.comp ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk ?_)
      refine boundaryObs_continuous_family q (fun s : ℝ=>attemptCoefficient P q _ k (t-s)) (fun j =>
        (attemptCoefficient_continuous P hP q (fun _=>1) k j).comp
          ((continuous_const : Continuous (fun _ : ℝ => t)).sub continuous_id)) z
    change ev (∫ s in 0..t, F s)=_
    rw [← ev.intervalIntegral_comp_comm (HC.intervalIntegrable 0 t)]
    have HE (s : ℝ) (hs : s∈Set.uIcc 0 t) : ev (F s)=(t-s)^k/(k.factorial:ℝ) := by
      rw [Set.uIcc_of_le ht] at hs
      let c := (t-s)^k/(k.factorial:ℝ)
      have E : attemptCoefficient P q (fun _=>1) k (t-s) =
          (fun _ => c • (1:FrontObs)) := by
        funext j
        ext y
        simp [c,ih (t-s) (sub_nonneg.mpr hs.2) j y,smul_eq_mul]
      have G : boundaryObs q (fun _=> c • (1:FrontObs)) z = c • 1 := by
        ext y; rw [boundaryObs_exact]; simp [smul_eq_mul]; ring
      dsimp [F]
      rw [E,G,hScal s hs.1,hOne s hs.1]
      simp [ev,c,smul_eq_mul]
    rw [intervalIntegral.integral_congr HE]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k),
        sub_self,sub_zero,integral_pow]
    simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
    ring

end FA1FFront

