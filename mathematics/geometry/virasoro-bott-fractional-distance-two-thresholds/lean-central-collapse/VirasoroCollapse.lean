import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace VirasoroCollapse
def shapeDerivative (d x : ℝ) := -d * Real.cos x / (1 - d * Real.sin x)
def hol (d : ℝ) := ∫ x in (0:ℝ)..(2*Real.pi), shapeDerivative d x ^ 2
def good : Set ℝ := Icc 0 (1/2)

lemma denom_bounds {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    (1/2 : ℝ) ≤ 1 - d * Real.sin x ∧ 1 - d * Real.sin x ≤ 3/2 := by
  obtain ⟨hd0,hd1⟩ := (show 0 ≤ d ∧ d ≤ 1/2 from hd)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one x) hd0]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin x) hd0]

lemma cont_shape {d : ℝ} (hd : d ∈ good) : Continuous (shapeDerivative d) := by
  unfold shapeDerivative
  exact ((continuous_const.mul Real.continuous_cos).div
    (continuous_const.sub (continuous_const.mul Real.continuous_sin))
    (fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (denom_bounds hd x).1).ne'))

lemma shapeBound {d : ℝ} (hd : d ∈ good) (x : ℝ) : |shapeDerivative d x| ≤ 1 := by
  unfold shapeDerivative
  have hd0 : 0 ≤ d := hd.1
  have hp : 0 < 1-d*Real.sin x := by linarith [(denom_bounds hd x).1]
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hd0, abs_of_pos hp]
  exact (div_le_iff₀ (by linarith [(denom_bounds hd x).1])).2
    (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos x,Real.cos_le_one x⟩) hd.1,
      (denom_bounds hd x).1, hd.2])

lemma hol_cont : ContinuousOn hol good := by
  intro d hd
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => (1:ℝ))
  · exact (show ∀ᶠ x in 𝓝[good] d, x ∈ good from self_mem_nhdsWithin).mono
      (fun t ht => (cont_shape ht).pow 2 |>.aestronglyMeasurable)
  · exact (show ∀ᶠ x in 𝓝[good] d, x ∈ good from self_mem_nhdsWithin).mono
      (fun t ht => Eventually.of_forall fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [shapeBound ht x, neg_abs_le (shapeDerivative t x), le_abs_self (shapeDerivative t x)])
  · exact continuous_const.intervalIntegrable _ _
  · refine Eventually.of_forall (fun x _ => ?_)
    unfold shapeDerivative
    have hp : 0 < 1-d*Real.sin x := by linarith [(denom_bounds hd x).1]
    exact ((continuous_id.neg.mul continuous_const).continuousWithinAt.div
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt hp.ne').pow 2

lemma hol_zero : hol 0 = 0 := by simp [hol, shapeDerivative]

lemma hol_lower {d : ℝ} (hd : d ∈ good) : (4/9)*Real.pi*d^2 ≤ hol d := by
  have e : (∫ x in (0:ℝ)..2*Real.pi, ((4/9)*d^2)*Real.cos x ^ 2) =
      (4/9)*Real.pi*d^2 := by
    rw [intervalIntegral.integral_const_mul, integral_cos_sq]
    simp [Real.cos_two_pi, Real.sin_two_pi]
    ring
  rw [← e]
  apply intervalIntegral.integral_mono_on (by positivity)
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _)
    (((cont_shape hd).pow 2).intervalIntegrable _ _)
  intro x _
  have hb := denom_bounds hd x
  have hp : 0 < 1-d*Real.sin x := by linarith
  unfold shapeDerivative
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hp), mul_pow, neg_sq]
  have ho : (1 - d * Real.sin x)^2 ≤ (3/2:ℝ)^2 := by nlinarith [mul_self_le_mul_self hp.le hb.2]
  nlinarith [mul_le_mul_of_nonneg_left ho (sq_nonneg (d*Real.cos x))]

lemma exact_amplitude (A n : ℝ) (hA : 0 ≤ A) (hn : 0 < n)
    (hsmall : A/(Real.pi*n) ≤ Real.pi/9) :
    ∃ d ∈ good, Real.pi*n*hol d = A ∧ d^2 ≤ 9*A/(4*Real.pi^2*n) := by
  have ht : 0 ≤ A/(Real.pi*n) := by positivity
  have he : A/(Real.pi*n) ∈ Icc (hol 0) (hol (1/2)) := by
    rw [hol_zero]
    refine ⟨ht, hsmall.trans ?_⟩
    have H := hol_lower (show (1/2:ℝ) ∈ good from ⟨by norm_num,le_rfl⟩)
    linarith
  obtain ⟨d,hd,heq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) hol_cont he
  refine ⟨d,hd,?_,?_⟩
  · rw [heq]
    field_simp
  · apply (le_div_iff₀ (by positivity : 0 < 4 * Real.pi^2*n)).2
    have H := hol_lower hd
    rw [heq] at H
    have HH := (le_div_iff₀ (by positivity : 0 < Real.pi*n)).mp H
    nlinarith
def lift (d x : ℝ) := x + d * Real.cos x
lemma lift_deriv (d x : ℝ) : HasDerivAt (lift d) (1-d*Real.sin x) x := by
  have h := (hasDerivAt_id x).add ((Real.hasDerivAt_cos x).const_mul d)
  convert h using 1
  ring
lemma lift_mono {d : ℝ} (hd : d ∈ good) : StrictMono (lift d) :=
  strictMono_of_hasDerivAt_pos (lift_deriv d) (fun x => by linarith [(denom_bounds hd x).1])
lemma lift_surj {d : ℝ} (hd : d ∈ good) : Function.Surjective (lift d) := by
  intro y
  have h1 : lift d (y-1) ≤ y := by
    unfold lift
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (y-1)) hd.1, hd.2]
  have h2 : y ≤ lift d (y+1) := by
    unfold lift
    linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (y+1)) hd.1, hd.2]
  have hc : Continuous (lift d) := continuous_id.add (continuous_const.mul Real.continuous_cos)
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (by linarith : y-1 ≤ y+1) hc.continuousOn ⟨h1,h2⟩
  exact ⟨x,e⟩
def liftIso {d : ℝ} (hd : d ∈ good) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (lift d) (lift_mono hd) (lift_surj hd)
def inverseLift {d : ℝ} (hd : d ∈ good) : ℝ → ℝ := (liftIso hd).symm
lemma inverseLift_eq {d : ℝ} (hd : d ∈ good) (x : ℝ) : lift d (inverseLift hd x) = x :=
  (liftIso hd).apply_symm_apply x
lemma inverseLift_left {d : ℝ} (hd : d ∈ good) (x : ℝ) : inverseLift hd (lift d x) = x :=
  (liftIso hd).symm_apply_apply x

lemma lift_period (d x : ℝ) :
    lift d (x+2*Real.pi) = lift d x+2*Real.pi := by
  unfold lift
  rw [Real.cos_add_two_pi]
  ring
lemma inv_period {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    inverseLift hd (x+2*Real.pi) = inverseLift hd x+2*Real.pi := by
  apply (lift_mono hd).injective
  rw [lift_period, inverseLift_eq, inverseLift_eq]

lemma inv_deriv {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    HasDerivAt (inverseLift hd) (1-d*Real.sin (inverseLift hd x))⁻¹ x := by
  have hc : Continuous (inverseLift hd) := (liftIso hd).symm.continuous
  exact (lift_deriv d (inverseLift hd x)).of_local_left_inverse hc.continuousAt
    (by linarith [(denom_bounds hd (inverseLift hd x)).1])
    (Eventually.of_forall (inverseLift_eq hd))

def v₁ {d : ℝ} (hd : d ∈ good) (x : ℝ) :=
  -(Real.sin (inverseLift hd x)) / (1-d*Real.sin (inverseLift hd x))
def v₂ {d : ℝ} (hd : d ∈ good) (x : ℝ) :=
  (Real.cos (inverseLift hd x)) / (1-d*Real.sin (inverseLift hd x))
def p₁ {d : ℝ} (hd : d ∈ good) (x : ℝ) := Real.cos (inverseLift hd x)
def p₂ {d : ℝ} (hd : d ∈ good) (x : ℝ) := Real.sin (inverseLift hd x)

lemma p₁_deriv {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    HasDerivAt (p₁ hd) (v₁ hd x) x := by
  exact (Real.hasDerivAt_cos (inverseLift hd x)).comp x (inv_deriv hd x)

lemma p₂_deriv {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    HasDerivAt (p₂ hd) (v₂ hd x) x := by
  exact (Real.hasDerivAt_sin (inverseLift hd x)).comp x (inv_deriv hd x)

lemma p₁_periodic {d : ℝ} (hd : d ∈ good) :
    Function.Periodic (p₁ hd) (2*Real.pi) := by
  intro x
  simp only [p₁, inv_period, Real.cos_add_two_pi]

lemma p₂_periodic {d : ℝ} (hd : d ∈ good) :
    Function.Periodic (p₂ hd) (2*Real.pi) := by
  intro x
  simp only [p₂, inv_period, Real.sin_add_two_pi]

lemma v₁_periodic {d : ℝ} (hd : d ∈ good) :
    Function.Periodic (v₁ hd) (2*Real.pi) := by
  intro x
  simp only [v₁, inv_period, Real.sin_add_two_pi]

lemma v₂_periodic {d : ℝ} (hd : d ∈ good) :
    Function.Periodic (v₂ hd) (2*Real.pi) := by
  intro x
  simp only [v₂, inv_period, Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma v₁_deriv {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    HasDerivAt (v₁ hd) (-p₁ hd x / (1-d*p₂ hd x)^3) x := by
  have hp : 0 < 1-d*p₂ hd x := by unfold p₂; linarith [(denom_bounds hd (inverseLift hd x)).1]
  have H := (p₂_deriv hd x).neg.div
    ((hasDerivAt_const x 1).sub ((p₂_deriv hd x).const_mul d)) hp.ne'
  convert H using 1
  simp only [v₂, p₁, p₂, Pi.sub_apply, Pi.neg_apply, neg_mul, zero_sub] at *
  field_simp [hp.ne']
  ring

lemma v₂_deriv {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    HasDerivAt (v₂ hd) ((d-p₂ hd x)/(1-d*p₂ hd x)^3) x := by
  have hp : 0 < 1-d*p₂ hd x := by unfold p₂; linarith [(denom_bounds hd (inverseLift hd x)).1]
  have H := (p₁_deriv hd x).div
    ((hasDerivAt_const x 1).sub ((p₂_deriv hd x).const_mul d)) hp.ne'
  convert H using 1
  simp only [v₁, v₂, p₁, p₂, Pi.sub_apply, Pi.neg_apply, zero_sub] at *
  field_simp [hp.ne']
  have ht := Real.sin_sq_add_cos_sq (inverseLift hd x)
  linear_combination (-d) * ht

end VirasoroCollapse

open MeasureTheory Set
open scoped Topology
noncomputable section
namespace VirasoroCollapse
def period : ℝ := 2*Real.pi
lemma period_pos : 0 < period := by unfold period; positivity
section PeriodicIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_period {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f period) (a : ℝ) :
    (∫ x in a..a+period, f x) = ∫ x in 0..period, f x := by
  have hs : (∫ x in period..a+period, f x) = ∫ x in 0..a, f x := by
    have ha := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := a) f period
    have he : (fun x => f (x+period)) = f := funext hp
    simpa only [he, zero_add] using ha.symm
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 a) (hf.intervalIntegrable (μ := volume) a (a+period))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 period) (hf.intervalIntegrable (μ := volume) period (a+period))
  rw [hs] at hb
  rw [← hb] at ha
  exact add_left_cancel (ha.trans (add_comm _ _))

lemma integral_period_nat {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f period) (n : ℕ) (a : ℝ) :
    (∫ x in a..a+(n:ℝ)*period, f x) = (n:ℝ) • ∫ x in 0..period, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) a (a+(n:ℝ)*period))
        (hf.intervalIntegrable (μ := volume) (a+(n:ℝ)*period) (a+(n:ℝ)*period+period)),
      ih, integral_period hf hp, add_smul, one_smul]
lemma integral_highfreq {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f period) {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (∫ x in 0..period, f ((n:ℝ)*x-θ)) = ∫ x in 0..period, f x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_mul_left (fun x => f (x + -θ)) hn'.ne',
    intervalIntegral.integral_comp_add_right, mul_zero, zero_add]
  rw [add_comm ((n:ℝ)*period)]
  rw [integral_period_nat hf hp, smul_smul, inv_mul_cancel₀ hn'.ne', one_smul]
end PeriodicIntegral

def angularVelocity (d : ℝ) (n : ℕ) (θ : ℝ) :=
  (1/2:ℝ) * ∫ x in 0..period, -(shapeDerivative d ((n:ℝ)*x-θ)) *
    ((n:ℝ) * shapeDerivative d ((n:ℝ)*x-θ))

lemma angularVelocity_eq {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    angularVelocity d n θ = -(n:ℝ)/2 * hol d := by
  have hperiod : Function.Periodic (fun x => shapeDerivative d x ^ 2) period := by
    intro x
    simp [shapeDerivative, period, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have he (x : ℝ) : -(shapeDerivative d ((n:ℝ)*x-θ)) *
    ((n:ℝ) * shapeDerivative d ((n:ℝ)*x-θ)) =
      -(n:ℝ) * (shapeDerivative d ((n:ℝ)*x-θ))^2 := by ring
  unfold angularVelocity
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_highfreq ((cont_shape hd).pow 2) hperiod hn θ]
  unfold hol period
  ring

def radialVelocity (d : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1/2:ℝ) * ∫ x in 0..period, (-d*Real.sin (n*x)/(1-d*t*Real.sin (n*x))) *
    (n * shapeDerivative (d*t) (n*x))

def centralLoop (d : ℝ) (n : ℕ) : ℝ :=
  (∫ t in (0:ℝ)..1, radialVelocity d n t) +
  (∫ θ in 0..period, angularVelocity d n θ) +
  ∫ t in (0:ℝ)..1, -radialVelocity d n (1-t)

lemma centralLoop_eq {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) :
    centralLoop d n = -Real.pi*n*hol d := by
  unfold centralLoop
  simp_rw [angularVelocity_eq hd hn]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_const]
  simp [period]
  ring

end VirasoroCollapse

open MeasureTheory Set
noncomputable section
namespace VirasoroCollapse
def legPhi (d : ℝ) (n : ℕ) (θ x : ℝ) :=
  x+d/(n:ℝ)*Real.cos ((n:ℝ)*x-θ)

def angularLog (d : ℝ) (n : ℕ) (θ x : ℝ) :=
  Real.log (1-d*Real.sin ((n:ℝ)*x-θ))

lemma phi_space_deriv (d : ℝ) {n : ℕ} (hn : 0 < n) (θ x : ℝ) :
    HasDerivAt (legPhi d n θ) (1-d*Real.sin ((n:ℝ)*x-θ)) x := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha := (((hasDerivAt_id x).const_mul (n:ℝ)).sub_const θ).cos.const_mul (d/(n:ℝ))
  convert (hasDerivAt_id x).add ha using 1
  simp only [id_eq, Pi.add_apply, one_mul]
  field_simp
  ring

lemma phi_angle_deriv (d : ℝ) (n : ℕ) (θ x : ℝ) :
    HasDerivAt (fun θ => legPhi d n θ x) (d/(n:ℝ)*Real.sin ((n:ℝ)*x-θ)) θ := by
  have ha := (((hasDerivAt_id θ).const_sub ((n:ℝ)*x)).cos.const_mul (d/(n:ℝ)))
  convert (hasDerivAt_const θ x).add ha using 1
  simp

lemma log_angle_deriv {d : ℝ} (hd : d ∈ good) (n : ℕ) (θ x : ℝ) :
    HasDerivAt (fun θ => angularLog d n θ x) (-(shapeDerivative d ((n:ℝ)*x-θ))) θ := by
  have h := ((hasDerivAt_id θ).const_sub ((n:ℝ)*x)).sin.const_mul d
  have hp : (1-d*Real.sin ((n:ℝ)*x-θ)) ≠ 0 := by
    linarith [(denom_bounds hd ((n:ℝ)*x-θ)).1]
  convert ((hasDerivAt_const θ 1).sub h).log hp using 1
  simp only [shapeDerivative, Pi.sub_apply, id_eq, neg_mul, mul_neg, zero_sub, mul_neg, mul_one]
  ring

lemma log_space_deriv {d : ℝ} (hd : d ∈ good) (n : ℕ) (θ x : ℝ) :
    HasDerivAt (angularLog d n θ) ((n:ℝ)*(shapeDerivative d ((n:ℝ)*x-θ))) x := by
  have h := (((hasDerivAt_id x).const_mul (n:ℝ)).sub_const θ).sin.const_mul d
  have hp : (1-d*Real.sin ((n:ℝ)*x-θ)) ≠ 0 := by
    linarith [(denom_bounds hd ((n:ℝ)*x-θ)).1]
  convert ((hasDerivAt_const x 1).sub h).log hp using 1
  simp only [shapeDerivative, Pi.sub_apply, id_eq, neg_mul, mul_neg, zero_sub, mul_one]
  ring

lemma euler_phase {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ x : ℝ) :
    inverseLift hd ((n:ℝ)*legPhi d n θ x-θ) = (n:ℝ)*x-θ := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n:ℝ)*legPhi d n θ x-θ = lift d ((n:ℝ)*x-θ) by
    unfold legPhi lift; field_simp; ring]
  exact inverseLift_left hd _

end VirasoroCollapse
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace VirasoroCollapse
def twist (k : ℤ) (x : ℝ) : ℂ := Complex.exp (-(k:ℂ)*Complex.I*(x:ℂ))

def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ := (∫ x in 0..period, f x * twist k x) / (period:ℂ)

lemma twist_add (k : ℤ) (x y : ℝ) : twist k (x+y) = twist k x * twist k y := by
  unfold twist
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma twist_norm (k : ℤ) (x : ℝ) : ‖twist k x‖ = 1 := by
  unfold twist
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma twist_period (k : ℤ) : Function.Periodic (twist k) period := by
  intro x
  rw [twist_add]
  have he : twist k period = 1 := by
    unfold twist period
    rw [Complex.exp_eq_one_iff]
    refine ⟨-k,?_⟩
    push_cast
    ring
  rw [he,mul_one]

lemma twist_deriv (k : ℤ) (x : ℝ) :
    HasDerivAt (twist k) (-(k:ℂ)*Complex.I*twist k x) x := by
  have d := ((hasDerivAt_id (x:ℂ)).const_mul (-(k:ℂ)*Complex.I)).comp_ofReal
  convert d.cexp using 1
  simp [twist, mul_comm]

lemma fourier_by_parts (f df : ℝ → ℂ) (k : ℤ) (hc : Continuous df)
    (hfd : ∀ x, HasDerivAt f (df x) x) (hf : Function.Periodic f period) :
    coeff df k = (k:ℂ)*Complex.I * coeff f k := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hfd x).continuousAt)
  have htc : Continuous (twist k) := continuous_iff_continuousAt.mpr (fun x => (twist_deriv k x).continuousAt)
  have hdt : Continuous (fun x => -(k:ℂ)*Complex.I*twist k x) := continuous_const.mul htc
  have H := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hfc.continuousOn htc.continuousOn
    (fun x _ => hfd x) (fun x _ => twist_deriv k x) (hc.intervalIntegrable (μ:=volume) 0 period)
    (hdt.intervalIntegrable 0 period)
  have fe : f period = f 0 := by simpa only [zero_add] using hf 0
  have te : twist k period = twist k 0 := by simpa only [zero_add] using twist_period k 0
  rw [fe,te,sub_self] at H
  have e (x : ℝ) : f x * (-(k:ℂ)*Complex.I*twist k x) =
      (-(k:ℂ)*Complex.I)*(f x*twist k x) := by ring
  simp_rw [e] at H
  rw [intervalIntegral.integral_add ((hc.mul htc).intervalIntegrable 0 period)
      ((continuous_const.mul (hfc.mul htc)).intervalIntegrable 0 period),
    intervalIntegral.integral_const_mul] at H
  unfold coeff
  linear_combination H / (period:ℂ)

lemma coeff_bound (f : ℝ → ℂ) (C : ℝ) (k : ℤ) (hf : ∀ x, ‖f x‖ ≤ C) :
    ‖coeff f k‖ ≤ C := by
  unfold coeff
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,abs_of_pos period_pos]
  apply (div_le_iff₀ period_pos).2
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=period) (C:=C) (f:=fun x => f x*twist k x)
    (fun x _ => by simpa [norm_mul, twist_norm] using hf x)
  simpa [abs_of_pos period_pos,mul_comm] using hb
def faster (f : ℝ → ℂ) (n : ℕ) (θ x : ℝ) := f ((n:ℝ)*x-θ)

lemma faster_period {f : ℝ → ℂ} (hp : Function.Periodic f period) (n : ℕ) (θ : ℝ) :
    Function.Periodic (faster f n θ) period := by
  intro x
  unfold faster
  convert (hp.nsmul n) ((n:ℝ)*x-θ) using 2
  simp only [nsmul_eq_mul]; ring

lemma coeff_nondvd {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (θ : ℝ) (k : ℤ) (hk : ¬(n:ℤ)∣k) :
    coeff (faster f n θ) k = 0 := by
  let F := fun x => faster f n θ x * twist k x
  have hFn : Continuous F := by
    unfold F faster twist
    fun_prop
  have hFp : Function.Periodic F period := fun x => by
    unfold F
    rw [faster_period hp n θ x, twist_period k x]
  let t := period/(n:ℝ)
  have e := integral_period hFn hFp t
  have hτ : (∫ x in (0:ℝ)..period, F (x+t)) = ∫ x in (0:ℝ)..period, F x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm period t, e]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hshift (x : ℝ) : F (x+t) = (twist k t) * F x := by
    unfold F
    rw [twist_add]
    have e : faster f n θ (x+t) = faster f n θ x := by
      unfold faster
      rw [show (n:ℝ)*(x+t)-θ = (n:ℝ)*x-θ+period by dsimp [t]; field_simp; ring, hp]
    rw [e]
    ring
  simp_rw [hshift] at hτ
  rw [intervalIntegral.integral_const_mul] at hτ
  have hneq : twist k t ≠ 1 := by
    intro h
    apply hk
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hp₀ : (period:ℂ) ≠ 0 := by exact_mod_cast period_pos.ne'
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hm' : -(k:ℂ) = (m:ℂ)*(n:ℂ) := by
      unfold twist at h
      dsimp [twist,t,period] at hm
      push_cast at hm
      field_simp [hnc] at hm
      simpa [mul_comm] using hm
    have e : -(k:ℤ) = m * (n:ℤ) := by exact_mod_cast hm'
    refine ⟨-m,?_⟩
    calc
      k = -(m * (n:ℤ)) := by omega
      _ = (n:ℤ) * -m := by ring
  have hv : (∫ x in (0:ℝ)..period, F x) = 0 := by
    by_contra h
    apply hneq
    exact mul_right_cancel₀ h (by simpa using hτ)
  change (∫ x in 0..period, F x) / (period:ℂ) = 0
  rw [hv,zero_div]

lemma coeff_dvd {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (θ : ℝ) (k : ℤ) :
    coeff (faster f n θ) (n*k) = twist k θ * coeff f k := by
  unfold coeff
  have hh (x : ℝ) :
      faster f n θ x * twist (n*k) x =
        twist k θ * (f ((n:ℝ)*x-θ) * twist k ((n:ℝ)*x-θ)) := by
    unfold faster
    have h : twist (n*k) x = twist k θ * twist k ((n:ℝ)*x-θ) := by
      rw [← twist_add]
      unfold twist
      push_cast
      congr 1
      ring
    rw [h]; ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul, integral_highfreq (f:=fun x => f x * twist k x)
    (by unfold twist; fun_prop) (fun x => by dsimp; rw [hp x, twist_period k x]) hn θ]
  ring

end VirasoroCollapse

open MeasureTheory ENNReal Filter Set
open scoped ENNReal Topology
noncomputable section
namespace VirasoroCollapse
def coeffWeight (s : ℝ) (k : ℤ) : ℝ := (1+(k:ℝ)^2)^s

def normSq (s : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ := ∑' k : ℤ, ENNReal.ofReal (coeffWeight s k * ‖coeff f k‖^2)

lemma support_sum {n : ℕ} (hn : 0 < n) {F : ℤ → ℝ≥0∞}
    (hF : ∀ k, ¬(n:ℤ)∣k → F k = 0) :
    (∑' k : ℤ, F k) = ∑' k : ℤ, F ((n:ℤ)*k) := by
  let i := fun k : ℤ => (n:ℤ)*k
  have hi : Function.Injective i := fun k l e => mul_left_cancel₀ (by exact_mod_cast hn.ne') e
  have hp : ∀ k ∉ Set.range i, F k = 0 := by
    intro k hk
    apply hF
    rintro ⟨j,hj⟩
    exact hk ⟨j,hj.symm⟩
  let e := Equiv.ofInjective i hi
  calc
    _ = ∑' k : Set.range i, F k := (tsum_subtype_eq_of_support_subset (fun k hkF => by
      by_contra hkr; exact hkF (hp k hkr))).symm
    _ = _ := (e.tsum_eq (fun k : Set.range i => F k)).symm

lemma summable_weight (s : ℝ) (hs0 : 0 ≤ s) (hs : s < 3/2) :
     Summable (fun k : ℤ => (1+(k:ℝ)^2)^(s-2)) := by
  let b := 4-2*s
  have hb : 1 < b := by dsimp [b]; linarith
  let F := fun k : ℤ => if k = 0 then (1:ℝ) else |(k:ℝ)|^(-b)
  have hsum : Summable F := by
    apply (Real.summable_abs_int_rpow hb).congr_cofinite
    filter_upwards [show {0}ᶜ ∈ Filter.cofinite from (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with k hk
    simp only [F, Set.mem_compl_iff, Set.mem_singleton_iff] at *
    rw [if_neg hk]
  apply hsum.of_nonneg_of_le (fun k => by positivity)
  intro k
  by_cases hk : k = 0
  · simp [F,hk]
  · rw [show F k = |(k:ℝ)|^(-b) by simp [F,hk]]
    have hkk : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    have H := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hkk)
      (show |(k:ℝ)|^2 ≤ 1+(k:ℝ)^2 by rw [sq_abs]; linarith)
      (show s-2 ≤ 0 by linarith)
    rw [← Real.rpow_natCast |(k:ℝ)| 2, ← Real.rpow_mul hkk.le] at H
    convert H using 1
    dsimp [b]
    ring

lemma faster_normSq_bound {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (θ s C : ℝ) (hs0 : 0 ≤ s) (hs : s < 3/2)
    (hC : 0 ≤ C) (hc : ∀ k : ℤ, ‖coeff f k‖ ≤ C/(1+(k:ℝ)^2)) :
    normSq s (faster f n θ) ≤ ENNReal.ofReal ((n:ℝ)^(2*s)*C^2) *
      ∑' k : ℤ, ENNReal.ofReal ((1+(k:ℝ)^2)^(s-2)) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold normSq
  rw [support_sum hn (fun k hk => by simp [coeff_nondvd hf hp hn θ k hk])]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [coeff_dvd hf hp hn θ, norm_mul, twist_norm, one_mul]
  unfold coeffWeight
  have hbase : 0 < 1+(k:ℝ)^2 := by positivity
  have hm : 1+(((n:ℤ)*k:ℤ):ℝ)^2 ≤ (n:ℝ)^2 * (1+(k:ℝ)^2) := by
    push_cast
    rw [mul_pow]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hnR 2]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((n:ℝ)^2 * (1+(k:ℝ)^2)) ^ s * (C/(1+(k:ℝ)^2))^2 :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hm hs0)
        (pow_le_pow_left₀ (norm_nonneg _) (hc k) 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hbase.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
      rw [div_pow, ← Real.rpow_natCast (1+(k:ℝ)^2) 2, Real.rpow_sub hbase]
      ring
end VirasoroCollapse
open MeasureTheory Set
noncomputable section
namespace VirasoroCollapse

lemma coeff_decay (f df dd : ℝ → ℂ) (hdf : ∀ x, HasDerivAt f (df x) x)
    (hdd : ∀ x, HasDerivAt df (dd x) x) (hddc : Continuous dd)
    (hf : Function.Periodic f period) (hdfp : Function.Periodic df period)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hb' : ∀ x, ‖dd x‖ ≤ 12) (k : ℤ) :
    ‖coeff f k‖ ≤ 24/(1+(k:ℝ)^2) := by
  by_cases hk : k = 0
  · subst k
    exact (coeff_bound f 1 0 hb).trans (by norm_num)
  have hd := fourier_by_parts df dd k hddc hdd hdfp
  have hc := fourier_by_parts f df k
    (continuous_iff_continuousAt.mpr (fun x => (hdd x).continuousAt)) hdf hf
  rw [hc] at hd
  have hc2 := congrArg norm hd
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at hc2
  rw [← mul_assoc, ← sq, sq_abs] at hc2
  have H := coeff_bound dd 12 k hb'
  rw [hc2] at H
  have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs]
    have hh : 1 ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Nat.succ_le_of_lt (Int.natAbs_pos.2 hk))
    exact_mod_cast hh
  have hksq : (1:ℝ) ≤ (k:ℝ)^2 := by
    rw [← sq_abs]
    nlinarith
  apply (le_div_iff₀ (by positivity : 0 < 1+(k:ℝ)^2)).2
  nlinarith [mul_le_mul_of_nonneg_right hksq (norm_nonneg (coeff f k))]

lemma profile_bound {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    ‖((p₁ hd x):ℂ)‖ ≤ 1 ∧ ‖((p₂ hd x):ℂ)‖ ≤ 1 := by
  simp only [p₁,p₂,Complex.norm_real,Real.norm_eq_abs,abs_le]
  exact ⟨⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩,⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩⟩

lemma profile_dd_bound {d : ℝ} (hd : d ∈ good) (x : ℝ) :
    ‖((-p₁ hd x / (1-d*p₂ hd x)^3:ℝ):ℂ)‖ ≤ 12 ∧
    ‖(((d-p₂ hd x)/(1-d*p₂ hd x)^3:ℝ):ℂ)‖ ≤ 12 := by
  have hδ : 0 ≤ d ∧ d ≤ 1/2 := hd
  have h0 : (1/2 : ℝ) ≤ 1-d*p₂ hd x := (denom_bounds hd _).1
  have h1 : 0 < (1-d*p₂ hd x)^3 := by positivity
  have h2 : (1/8:ℝ) ≤ (1-d*p₂ hd x)^3 := by
    exact (show (1/2:ℝ)^3 = 1/8 by norm_num) ▸ pow_le_pow_left₀ (by norm_num) h0 3
  have hp := profile_bound hd x
  simp only [Complex.norm_real,Real.norm_eq_abs] at *
  constructor
  · rw [abs_div, abs_of_pos h1, abs_neg]
    exact (div_le_iff₀ h1).2 (by linarith [hp.1])
  · rw [abs_div, abs_of_pos h1]
    apply (div_le_iff₀ h1).2
    have h := abs_sub d (p₂ hd x)
    rw [abs_of_nonneg hδ.1] at h
    linarith [hp.2]

lemma profile_decay {d : ℝ} (hd : d ∈ good) (k : ℤ) :
    ‖coeff (fun x => (p₁ hd x : ℂ)) k‖ ≤ 24/(1+(k:ℝ)^2) ∧
    ‖coeff (fun x => (p₂ hd x : ℂ)) k‖ ≤ 24/(1+(k:ℝ)^2) := by
  have hc : Continuous (inverseLift hd) := (liftIso hd).symm.continuous
  have hp1 : Continuous (p₁ hd) := Real.continuous_cos.comp hc
  have hp2 : Continuous (p₂ hd) := Real.continuous_sin.comp hc
  have hz (x : ℝ) : 1-d*p₂ hd x ≠ 0 := by
    change 1-d*Real.sin (inverseLift hd x) ≠ 0
    linarith [(denom_bounds hd (inverseLift hd x)).1]
  have H : Continuous (fun x => (1-d*p₂ hd x)^3) :=
    (continuous_const.sub (continuous_const.mul hp2)).pow 3
  exact ⟨coeff_decay _ _ _ (fun x => (p₁_deriv hd x).ofReal_comp)
    (fun x => (v₁_deriv hd x).ofReal_comp)
    (Complex.continuous_ofReal.comp (hp1.neg.div H (fun x=>pow_ne_zero _ (hz x))))
    (fun x => congrArg Complex.ofReal (p₁_periodic hd x)) (fun x => congrArg Complex.ofReal (v₁_periodic hd x))
    (fun x => (profile_bound hd x).1) (fun x => (profile_dd_bound hd x).1) k,
    coeff_decay _ _ _ (fun x => (p₂_deriv hd x).ofReal_comp)
    (fun x => (v₂_deriv hd x).ofReal_comp)
    (Complex.continuous_ofReal.comp ((continuous_const.sub hp2).div H (fun x=>pow_ne_zero _ (hz x))))
    (fun x => congrArg Complex.ofReal (p₂_periodic hd x)) (fun x => congrArg Complex.ofReal (v₂_periodic hd x))
    (fun x => (profile_bound hd x).2) (fun x => (profile_dd_bound hd x).2) k⟩

end VirasoroCollapse
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace VirasoroCollapse
def speed (s : ℝ) (f : ℝ → ℂ) : ℝ := Real.sqrt (normSq s f).toReal

lemma coeff_mul_const (a : ℂ) (f : ℝ → ℂ) (k : ℤ) :
    coeff (fun x => a*f x) k = a * coeff f k := by
  unfold coeff
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma normSq_mul_const (s : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    normSq s (fun x => a * f x) = ENNReal.ofReal (‖a‖^2) * normSq s f := by
  unfold normSq
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [coeff_mul_const, norm_mul, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

lemma speed_mul_const (s : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    speed s (fun x => a*f x) = ‖a‖ * speed s f := by
  unfold speed
  rw [normSq_mul_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

def sumWeight (s : ℝ) : ℝ≥0∞ :=
     ∑' k : ℤ, ENNReal.ofReal ((1+(k:ℝ)^2)^(s-2))
def speedK (s : ℝ) := 24*Real.sqrt (sumWeight s).toReal

lemma faster_speed_bound {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f period)
    {n : ℕ} (hn : 0 < n) (θ s : ℝ) (hs0 : 0 ≤ s) (hs : s < 3/2)
    (hc : ∀ k : ℤ, ‖coeff f k‖ ≤ 24/(1+(k:ℝ)^2)) :
    speed s (faster f n θ) ≤ speedK s * (n:ℝ)^s := by
  have hS := (summable_weight s hs0 hs).tsum_ofReal_ne_top
  have hbound := faster_normSq_bound hf hp hn θ s 24 hs0 hs (by norm_num) hc
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (n:ℝ)^(2*s)*24^2)] at hreal
  unfold speed speedK
  apply Real.sqrt_le_iff.2
  refine ⟨(by positivity), ?_⟩
  have H : (n:ℝ)^(2*s) = ((n:ℝ)^s)^2 := by
    rw [← Real.rpow_natCast ((n:ℝ)^s) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [H] at hreal
  have S : (Real.sqrt (sumWeight s).toReal)^2 = (sumWeight s).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  rw [mul_pow, mul_pow, S]
  exact hreal.trans_eq (by unfold sumWeight; ring)

def clip (t : ℝ) : ℝ := max 0 (min 1 t)
lemma clip_range (t : ℝ) : 0 ≤ clip t ∧ clip t ≤ 1 := by
  unfold clip
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma amp_mem {d : ℝ} (hd : d ∈ good) {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    d*q ∈ good := ⟨mul_nonneg hd.1 h₀,
      (mul_le_mul_of_nonneg_left h₁ hd.1).trans_eq (mul_one d) |>.trans hd.2⟩

def radFun {d : ℝ} (hd : d ∈ good) (n : ℕ) (t : ℝ) : ℝ → ℂ :=
  fun x => (d/(n:ℝ):ℝ) * faster (fun y => (p₁ (amp_mem hd (clip_range t).1 (clip_range t).2) y : ℂ)) n 0 x

def downFun {d : ℝ} (hd : d ∈ good) (n : ℕ) (t : ℝ) : ℝ → ℂ :=
  fun x => -(d/(n:ℝ):ℝ) * faster (fun y => (p₁ (amp_mem hd
    (by linarith [(clip_range t).2] : 0 ≤ 1-clip t) (by linarith [(clip_range t).1])) y : ℂ)) n period x

def angFun {d : ℝ} (hd : d ∈ good) (n : ℕ) (t : ℝ) : ℝ → ℂ :=
  fun x => (d/(n:ℝ):ℝ) * faster (fun y => (p₂ hd y : ℂ)) n t x

lemma rad_speed {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (t s : ℝ)
    (hs0 : 0 ≤ s) (hs : s < 3/2) :
    speed s (radFun hd n t) ≤ (d/(n:ℝ)) * (speedK s*(n:ℝ)^s) := by
  let hp := amp_mem hd (clip_range t).1 (clip_range t).2
  unfold radFun
  rw [speed_mul_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.1 (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hd.1 (Nat.cast_nonneg n))
  have hc : Continuous (inverseLift hp) := (liftIso hp).symm.continuous
  exact faster_speed_bound
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc))
    (fun x => congrArg Complex.ofReal (p₁_periodic hp x)) hn 0 s hs0 hs
    (fun k => (profile_decay hp k).1)

lemma down_speed {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (t s : ℝ)
    (hs0 : 0 ≤ s) (hs : s < 3/2) :
    speed s (downFun hd n t) ≤ (d/(n:ℝ)) * (speedK s*(n:ℝ)^s) := by
  let hp := amp_mem hd (by linarith [(clip_range t).2] : 0 ≤ 1-clip t)
    (by linarith [(clip_range t).1])
  unfold downFun
  rw [speed_mul_const, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.1 (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hd.1 (Nat.cast_nonneg n))
  have hc : Continuous (inverseLift hp) := (liftIso hp).symm.continuous
  exact faster_speed_bound
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc))
    (fun x => congrArg Complex.ofReal (p₁_periodic hp x)) hn period s hs0 hs
    (fun k => (profile_decay hp k).1)

lemma ang_speed {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (t s : ℝ)
    (hs0 : 0 ≤ s) (hs : s < 3/2) :
    speed s (angFun hd n t) ≤ (d/(n:ℝ)) * (speedK s*(n:ℝ)^s) := by
  unfold angFun
  rw [speed_mul_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.1 (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hd.1 (Nat.cast_nonneg n))
  have hc : Continuous (inverseLift hd) := (liftIso hd).symm.continuous
  exact faster_speed_bound
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hc))
    (fun x => congrArg Complex.ofReal (p₂_periodic hd x)) hn t s hs0 hs
    (fun k => (profile_decay hd k).2)
end VirasoroCollapse
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace VirasoroCollapse

def loopLength {d : ℝ} (hd : d ∈ good) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed s (radFun hd n t))) +
  (∫⁻ t in Icc (0:ℝ) period, ENNReal.ofReal (speed s (angFun hd n t))) +
  ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed s (downFun hd n t))

lemma realLengthBound {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 3/2) :
    loopLength hd n s ≤ ENNReal.ofReal ((2+period) * (d/(n:ℝ)) * (speedK s*(n:ℝ)^s)) := by
  let B := (d/(n:ℝ))*(speedK s * (n:ℝ)^s)
  have hd' : 0 ≤ d := hd.1
  have hb : 0 ≤ B := by unfold B speedK; positivity
  have constBound (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (h : ∀ t, f t ≤ B) :
      (∫⁻ t in Icc (0:ℝ) L, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (L*B) := by
    calc
      _ ≤ ∫⁻ _ in Icc (0:ℝ) L, ENNReal.ofReal B :=
        lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (h t))
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul hb, mul_comm B L]
  unfold loopLength
  refine (add_le_add (add_le_add
    (constBound 1 zero_le_one _ (fun t => rad_speed hd hn t s hs0 hs))
    (constBound period period_pos.le _ (fun t => ang_speed hd hn t s hs0 hs)))
    (constBound 1 zero_le_one _ (fun t => down_speed hd hn t s hs0 hs))).trans_eq ?_
  have hpB : 0 ≤ period * B := mul_nonneg period_pos.le hb
  have h1B : 0 ≤ 1*B := mul_nonneg zero_le_one hb
  calc
    _ = ENNReal.ofReal ((1*B+period*B)+1*B) := by
      rw [ENNReal.ofReal_add (add_nonneg h1B hpB) h1B, ENNReal.ofReal_add h1B hpB]
    _ = _ := by congr 1; unfold B; ring

lemma amplitude_to_length {A : ℝ} (hA : 0 ≤ A) {d : ℝ} (hd : d ∈ good) {n : ℕ}
    (hn : 0 < n) (hAmp : d^2 ≤ 9*A/(4*Real.pi^2*n)) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 3/2) :
    loopLength hd n s ≤ ENNReal.ofReal
       (((2+period)*speedK s*Real.sqrt (9*A/(4*Real.pi^2))) * (n:ℝ)^(s-3/2)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have heq : 9*A/(4*Real.pi^2*n) = (9*A/(4*Real.pi^2))/n := by ring
  rw [heq] at hAmp
  have hA2 : 0 ≤ 9*A/(4*Real.pi^2) := by positivity
  have e := Real.sqrt_le_sqrt hAmp
  rw [Real.sqrt_sq hd.1, Real.sqrt_div hA2] at e
  refine (realLengthBound hd hn hs0 hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2+period)*(Real.sqrt (9*A/(4*Real.pi^2))/Real.sqrt n)/(n:ℝ) *
        (speedK s*(n:ℝ)^s) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (by unfold speedK; positivity)
      apply mul_le_mul_of_nonneg_left _ (by have := period_pos; linarith)
      exact div_le_div_of_nonneg_right e hnR.le
    _ = _ := by
      simp only [Real.sqrt_eq_rpow]
      rw [show (s-3/2)=(s-1/2)-1 by ring, Real.rpow_sub hnR,
        Real.rpow_sub hnR, Real.rpow_one]
      ring

theorem central_magnitude_collapse (s A : ℝ) (hs0 : 0 ≤ s) (hs : s < 3/2) (hA : 0 ≤ A) :
    ∀ ε > (0:ℝ), ∃ (n : ℕ) (hn : 0 < n) (d : ℝ) (hd : d ∈ good),
      centralLoop d n = -A ∧ loopLength hd n s < ENNReal.ofReal ε := by
  intro ε hε
  let K := (2+period)*speedK s*Real.sqrt (9*A/(4*Real.pi^2))
  have hz : Tendsto (fun n : ℕ => K*(n:ℝ)^(s-3/2)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 3/2-s by linarith)).comp tendsto_natCast_atTop_atTop
    have he : (fun n : ℕ => (fun x : ℝ => x ^ (-(3/2-s))) (n:ℝ)) =
              fun n : ℕ => (n:ℝ)^(s-3/2) := by funext; congr 1; ring
    change Tendsto (fun n : ℕ => (fun x : ℝ => x ^ (-(3/2-s))) (n:ℝ)) atTop (𝓝 0) at h
    rw [he] at h
    simpa only [mul_zero] using h.const_mul K
  have ht : ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^(s-3/2) < ε := hz (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  obtain ⟨m, hm⟩ := exists_nat_gt (9*A/(Real.pi^2))
  let n := max (max N m) 1
  have hn : 0 < n := (le_max_right _ 1).trans_lt' Nat.zero_lt_one
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hNm : m ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hNR : 9*A/(Real.pi^2) < (n:ℝ) := hm.trans_le (by exact_mod_cast hNm)
  have hp : 0 < Real.pi := Real.pi_pos
  have hsmall : A/(Real.pi*n) ≤ Real.pi/9 := by
    apply (div_le_iff₀ (by positivity : 0 < Real.pi*(n:ℝ))).2
    have H := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hNR
    nlinarith
  obtain ⟨d,hd,he,hamp⟩ := exact_amplitude A n hA hnR hsmall
  refine ⟨n,hn,d,hd,?_,?_⟩
  · rw [centralLoop_eq hd hn]
    nlinarith only [he]
  · have hl := amplitude_to_length hA hd hn hamp hs0 hs
    exact hl.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2
      (hN n ((le_max_left N m).trans (le_max_left _ _))))

end VirasoroCollapse
open MeasureTheory Set
noncomputable section
namespace VirasoroCollapse
lemma clip_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by
  unfold clip
  rw [min_eq_right ht.2, max_eq_right ht.1]

def upPhi (d : ℝ) (n : ℕ) (t x : ℝ) := legPhi (d*t) n 0 x
def downPhi (d : ℝ) (n : ℕ) (t x : ℝ) := legPhi (d*(1-t)) n period x
def upLog (d : ℝ) (n : ℕ) (t x : ℝ) := angularLog (d*t) n 0 x
def downLog (d : ℝ) (n : ℕ) (t x : ℝ) := angularLog (d*(1-t)) n period x

lemma loop_gluing (d : ℝ) (n : ℕ) (x : ℝ) :
    upPhi d n 0 x = x ∧ upPhi d n 1 x = legPhi d n 0 x ∧
    legPhi d n period x = downPhi d n 0 x ∧ downPhi d n 1 x = x := by
  simp [upPhi,downPhi,legPhi]

lemma up_eulerian {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (fun t => upPhi d n t x) ((radFun hd n t (upPhi d n t x)).re) t := by
  have hh := ((((hasDerivAt_id t).const_mul d).div_const (n:ℝ)).mul_const
    (Real.cos ((n:ℝ)*x))).const_add x
  have he : (radFun hd n t (upPhi d n t x)).re = d/(n:ℝ) * Real.cos ((n:ℝ)*x) := by
    unfold radFun faster p₁
    dsimp only
    have ht' := clip_of_mem ht
    have hp : d*clip t ∈ good := amp_mem hd (clip_range t).1 (clip_range t).2
    have eq := euler_phase hp hn 0 x
    simp only [sub_zero] at eq
    have ha : legPhi (d*clip t) n 0 x = upPhi d n t x := by rw [ht']; rfl
    rw [ha] at eq
    rw [sub_zero, eq]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  simpa [upPhi,legPhi, id_eq] using hh

lemma ang_eulerian {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (t x : ℝ) :
    HasDerivAt (fun t => legPhi d n t x) ((angFun hd n t (legPhi d n t x)).re) t := by
  have he : (angFun hd n t (legPhi d n t x)).re =
      d/(n:ℝ) * Real.sin ((n:ℝ)*x-t) := by
    unfold angFun faster p₂
    dsimp only
    rw [euler_phase hd hn]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  exact phi_angle_deriv d n t x

lemma down_eulerian {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (fun t => downPhi d n t x) ((downFun hd n t (downPhi d n t x)).re) t := by
  have hh := (((((hasDerivAt_id t).const_sub 1).const_mul d).div_const (n:ℝ)).mul_const
    (Real.cos ((n:ℝ)*x-period))).const_add x
  have he : (downFun hd n t (downPhi d n t x)).re = -(d/(n:ℝ)) * Real.cos ((n:ℝ)*x-period) := by
    unfold downFun faster p₁
    dsimp only
    have ht' := clip_of_mem ht
    have hp : d*(1-clip t) ∈ good := amp_mem hd
      (by linarith [(clip_range t).2]) (by linarith [(clip_range t).1])
    have eq := euler_phase hp hn period x
    have ha : legPhi (d*(1-clip t)) n period x = downPhi d n t x := by rw [ht']; rfl
    rw [ha] at eq
    rw [eq]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  simpa [downPhi,legPhi, id_eq, neg_div] using hh

lemma upLog_time_deriv {d t : ℝ} (hd : d ∈ good) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => upLog d n t x)
      (-d*Real.sin (n*x)/(1-d*t*Real.sin (n*x))) t := by
  have hp : 1-d*t*Real.sin (n*x) ≠ 0 := by
    linarith [(denom_bounds (amp_mem hd ht.1 ht.2) ((n:ℝ)*x)).1]
  convert ((hasDerivAt_const t 1).sub
    (((hasDerivAt_id t).const_mul d).mul_const (Real.sin (n*x)))).log hp using 1
  simp only [upLog,angularLog,sub_zero,Pi.sub_apply,id_eq,one_mul]
  simp only [Pi.sub_apply, id_eq]
  ring

lemma radialVelocity_actual {d t : ℝ} (hd : d ∈ good) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    radialVelocity d n t = (1/2:ℝ) * ∫ x in 0..period,
      deriv (fun t => upLog d n t x) t * deriv (upLog d n t) x := by
  unfold radialVelocity
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(upLog_time_deriv hd ht n x).deriv]
  change _ = _ * deriv (angularLog (d*t) n 0) x
  rw [(log_space_deriv (amp_mem hd ht.1 ht.2) n 0 x).deriv, sub_zero]

lemma angularVelocity_actual {d : ℝ} (hd : d ∈ good) (n : ℕ) (θ : ℝ) :
    angularVelocity d n θ = (1/2:ℝ) * ∫ x in 0..period,
      deriv (fun θ => angularLog d n θ x) θ * deriv (angularLog d n θ) x := by
  unfold angularVelocity
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [(log_angle_deriv hd n θ x).deriv, (log_space_deriv hd n θ x).deriv]

lemma downLog_eq (d : ℝ) (n : ℕ) (t x : ℝ) : downLog d n t x = upLog d n (1-t) x := by
  simp [downLog, upLog, angularLog, period, Real.sin_sub_two_pi]

lemma downVelocity_actual {d t : ℝ} (hd : d ∈ good) (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    -radialVelocity d n (1-t) = (1/2:ℝ) * ∫ x in 0..period,
      deriv (fun t => downLog d n t x) t * deriv (downLog d n t) x := by
  have hrev : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [radialVelocity_actual hd hrev]
  simp_rw [downLog_eq]
  have hP (x : ℝ) := (upLog_time_deriv hd hrev n x).comp t ((hasDerivAt_id t).const_sub 1)
  have e (x : ℝ) :
    deriv (fun t => upLog d n (1-t) x) t = -deriv (fun t => upLog d n t x) (1-t) := by
    have heq := (hP x).deriv
    change deriv (fun u => upLog d n (1-u) x) t = _ at heq
    rw [heq, (upLog_time_deriv hd hrev n x).deriv]
    norm_num
  have hfun : downLog d n t = upLog d n (1-t) := funext (downLog_eq d n t)
  rw [hfun]
  simp_rw [e, neg_mul, intervalIntegral.integral_neg]
  ring

lemma legPhi_periodic (d : ℝ) (n : ℕ) (θ x : ℝ) :
    legPhi d n θ (x+period) = legPhi d n θ x+period := by
  have hp : Function.Periodic Real.cos period := by
    intro x
    exact Real.cos_add_two_pi x
  unfold legPhi
  rw [show (n:ℝ)*(x+period)-θ = (n:ℝ)*x-θ+n • period by simp [nsmul_eq_mul]; ring,
    (hp.nsmul n) ((n:ℝ)*x-θ)]
  ring

lemma legPhi_positive {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ x : ℝ) :
    0 < deriv (legPhi d n θ) x := by
  rw [(phi_space_deriv d hn θ x).deriv]
  linarith [(denom_bounds hd ((n:ℝ)*x-θ)).1]

end VirasoroCollapse
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace VirasoroCollapse

def reversedSpeed (L : ℝ) (f : ℝ → ℝ → ℂ) (t x : ℝ) := -f (L-t) x
lemma reversal_lintegral (L : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc (0:ℝ) L, F (L-t)) = ∫⁻ t in Icc (0:ℝ) L, F t := by
  let e : ℝ ≃ᵐ ℝ := ⟨⟨fun t => L-t, fun t => L-t, fun t => sub_sub_cancel L t,
    fun t => sub_sub_cancel L t⟩, by change Measurable (fun t : ℝ => L-t); fun_prop,
    by change Measurable (fun t : ℝ => L-t); fun_prop⟩
  have hm := (volume : Measure ℝ).measurePreserving_sub_left L
  have hpre : (fun t : ℝ => L-t) ⁻¹' Icc 0 L = Icc 0 L := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1,hx.2]
  have hs := hm.restrict_preimage (s:=Icc 0 L) measurableSet_Icc
  rw [hpre] at hs
  exact (MeasurePreserving.lintegral_map_equiv F e hs).symm

lemma reverse_speed_norm (s L t : ℝ) (f : ℝ → ℝ → ℂ) :
    speed s (reversedSpeed L f t) = speed s (f (L-t)) := by
  change speed s (fun x => -f (L-t) x) = _
  have e : (fun x => -f (L-t) x) = fun x => (-1:ℂ) * f (L-t) x := by
    funext x
    ring
  rw [e, speed_mul_const]
  simp

def revLoopLength {d : ℝ} (hd : d ∈ good) (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed s (reversedSpeed 1 (downFun hd n) t))) +
  (∫⁻ t in Icc (0:ℝ) period, ENNReal.ofReal (speed s (reversedSpeed period (angFun hd n) t))) +
  ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (speed s (reversedSpeed 1 (radFun hd n) t))

lemma rev_loopLength {d : ℝ} (hd : d ∈ good) (n : ℕ) (s : ℝ) :
    revLoopLength hd n s = loopLength hd n s := by
  unfold revLoopLength loopLength
  simp_rw [reverse_speed_norm]
  rw [reversal_lintegral 1 (fun t => ENNReal.ofReal (speed s (downFun hd n t))),
    reversal_lintegral period (fun t => ENNReal.ofReal (speed s (angFun hd n t))),
    reversal_lintegral 1 (fun t => ENNReal.ofReal (speed s (radFun hd n t)))]
  abel

def revCentralLoop (d : ℝ) (n : ℕ) : ℝ :=
  (∫ t in (0:ℝ)..1, radialVelocity d n (1-(1-t))) +
  (∫ t in 0..period, -angularVelocity d n (period-t)) +
  ∫ t in (0:ℝ)..1, -radialVelocity d n (1-t)

lemma rev_centralLoop (d : ℝ) (n : ℕ) : revCentralLoop d n = -centralLoop d n := by
  unfold revCentralLoop centralLoop
  have e : (fun t => radialVelocity d n (1-(1-t))) = radialVelocity d n := by
    funext t
    congr 1
    ring
  rw [e]
  simp only [intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (radialVelocity d n) (1:ℝ),
    intervalIntegral.integral_comp_sub_left (angularVelocity d n) period]
  simp only [sub_self,sub_zero]
  ring

theorem central_fiber_collapse (s A : ℝ) (hs0 : 0 ≤ s) (hs : s < 3/2) :
    ∀ ε > (0:ℝ), ∃ (n : ℕ) (_ : 0 < n) (d : ℝ) (hd : d ∈ good) (reverse : Bool),
      (if reverse then revCentralLoop d n else centralLoop d n) = A ∧
      (if reverse then revLoopLength hd n s else loopLength hd n s) < ENNReal.ofReal ε := by
  intro ε hε
  by_cases hA : 0 ≤ A
  · obtain ⟨n,hn,d,hd,hc,hl⟩ := central_magnitude_collapse s A hs0 hs hA ε hε
    refine ⟨n,hn,d,hd,true,?_,?_⟩
    · change revCentralLoop d n = A
      rw [rev_centralLoop,hc,neg_neg]
    · change revLoopLength hd n s < ENNReal.ofReal ε
      rw [rev_loopLength]
      exact hl
  · obtain ⟨n,hn,d,hd,hc,hl⟩ := central_magnitude_collapse s (-A) hs0 hs (by linarith) ε hε
    exact ⟨n,hn,d,hd,false,by simpa using hc,by simpa using hl⟩

end VirasoroCollapse

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace VirasoroCollapse

lemma radialVelocity_cont {d : ℝ} (hd : d ∈ good) (n : ℕ) :
    ContinuousOn (radialVelocity d n) (Icc 0 1) := by
  unfold radialVelocity
  apply continuousOn_const.mul
  intro t ht
  have H : ∀ᶠ t' in 𝓝[Icc (0:ℝ) 1] t, t' ∈ Icc (0:ℝ) 1 := self_mem_nhdsWithin
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => (n:ℝ))
  · refine Filter.Eventually.mono H fun t' ht' => ?_
    have hm := amp_mem hd ht'.1 ht'.2
    have hc : Continuous (fun x => -d * Real.sin ((n:ℝ)*x)/(1-d*t'*Real.sin ((n:ℝ)*x))) := by
      apply (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div
        (continuous_const.sub (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
      intro x
      change 1-d*t'*Real.sin ((n:ℝ)*x) ≠ 0
      linarith [(denom_bounds hm ((n:ℝ)*x)).1]
    exact (hc.mul (continuous_const.mul ((cont_shape hm).comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · refine Filter.Eventually.mono H fun t' ht' => Eventually.of_forall fun x _ => ?_
    have hm := amp_mem hd ht'.1 ht'.2
    have hb := (denom_bounds hm ((n:ℝ)*x)).1
    have hp : 0 < 1-d*t'*Real.sin ((n:ℝ)*x) := by linarith
    have h0 : 0 ≤ d := hd.1
    have hh : |(-d*Real.sin ((n:ℝ)*x))/(1-d*t'*Real.sin ((n:ℝ)*x))| ≤ 1 := by
      rw [abs_div, abs_mul,abs_neg,abs_of_nonneg h0,abs_of_pos hp]
      apply (div_le_iff₀ hp).2
      have Hsin := abs_le.mpr ⟨Real.neg_one_le_sin ((n:ℝ)*x),Real.sin_le_one ((n:ℝ)*x)⟩
      linarith [mul_le_mul_of_nonneg_left Hsin h0,hd.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    have hs := shapeBound hm ((n:ℝ)*x)
    have hmul := mul_le_mul hh (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n))
      (by positivity) zero_le_one
    simpa using hmul
  · exact continuous_const.intervalIntegrable _ _
  · refine Eventually.of_forall (fun x _ => ?_)
    have hm := amp_mem hd ht.1 ht.2
    have hp : 1-d*t*Real.sin ((n:ℝ)*x) ≠ 0 := by linarith [(denom_bounds hm ((n:ℝ)*x)).1]
    have hc : Continuous (fun u => 1-d*u*Real.sin ((n:ℝ)*x)) := by fun_prop
    have hl : ContinuousWithinAt (fun u => (-d*Real.sin ((n:ℝ)*x))/(1-d*u*Real.sin ((n:ℝ)*x))) (Icc 0 1) t :=
      continuous_const.continuousWithinAt.div hc.continuousWithinAt hp
    have hr : Continuous (fun u => -(d*u)*Real.cos ((n:ℝ)*x)) := by fun_prop
    unfold shapeDerivative
    exact hl.mul (continuousWithinAt_const.mul (hr.continuousWithinAt.div hc.continuousWithinAt hp))

def upCenter (d : ℝ) (n : ℕ) (t : ℝ) := ∫ u in (0:ℝ)..t, radialVelocity d n u
def angCenter (d : ℝ) (n : ℕ) (t : ℝ) :=
  upCenter d n 1 + t * angularVelocity d n 0
def downCenter (d : ℝ) (n : ℕ) (t : ℝ) :=
  angCenter d n period + ∫ u in (0:ℝ)..t, -radialVelocity d n (1-u)

lemma primitive_derivative {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ∫ u in (0:ℝ)..t, f u) (f t) t := by
  have hc := (hf t ⟨ht.1.le,ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hfi : IntervalIntegrable f volume 0 t :=
    (hf.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hfi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) _ ht) hc

lemma up_horizontal {d : ℝ} (hd : d ∈ good) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (upCenter d n) ((1/2:ℝ) * ∫ x in 0..period,
      deriv (fun t => upLog d n t x) t * deriv (upLog d n t) x) t := by
  rw [← radialVelocity_actual hd ⟨ht.1.le,ht.2.le⟩]
  exact primitive_derivative (radialVelocity_cont hd n) ht

lemma ang_horizontal {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (angCenter d n) ((1/2:ℝ) * ∫ x in 0..period,
      deriv (fun θ => angularLog d n θ x) t * deriv (angularLog d n t) x) t := by
  rw [← angularVelocity_actual hd, angularVelocity_eq hd hn, ← angularVelocity_eq hd hn 0]
  simpa only [angCenter,Pi.add_apply,id_eq,zero_add,one_mul] using
    (hasDerivAt_const t (upCenter d n 1)).add ((hasDerivAt_id t).mul_const (angularVelocity d n 0))

lemma down_horizontal {d : ℝ} (hd : d ∈ good) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (downCenter d n) ((1/2:ℝ) * ∫ x in 0..period,
      deriv (fun t => downLog d n t x) t * deriv (downLog d n t) x) t := by
  rw [← downVelocity_actual hd ⟨ht.1.le,ht.2.le⟩]
  have hc : ContinuousOn (fun t => -radialVelocity d n (1-t)) (Icc 0 1) :=
    ((radialVelocity_cont hd n).comp (continuous_const.sub continuous_id).continuousOn
      (fun u hu => by change 1-u ∈ Icc (0:ℝ) 1; exact ⟨by linarith [hu.2],by linarith [hu.1]⟩)).neg
  exact (primitive_derivative hc ht).const_add _

lemma central_gluing {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) :
    upCenter d n 0 = 0 ∧ upCenter d n 1 = angCenter d n 0 ∧
    angCenter d n period = downCenter d n 0 ∧ downCenter d n 1 = centralLoop d n := by
  simp only [upCenter,angCenter,downCenter,intervalIntegral.integral_same,zero_mul,add_zero,
    true_and,centralLoop]
  simp_rw [angularVelocity_eq hd hn]
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul,mul_comm]
end VirasoroCollapse

open Set
noncomputable section
namespace VirasoroCollapse
def phiInv {d : ℝ} (hd : d ∈ good) (n : ℕ) (θ y : ℝ) :=
  (inverseLift hd ((n:ℝ)*y-θ)+θ)/(n:ℝ)

lemma phiInv_inverse {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ y : ℝ) :
    legPhi d n θ (phiInv hd n θ y) = y := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let r := inverseLift hd ((n:ℝ)*y-θ)
  have he : (n:ℝ)*phiInv hd n θ y-θ = r := by
    unfold phiInv r
    field_simp
    ring
  have ht := inverseLift_eq hd ((n:ℝ)*y-θ)
  change lift d r = _ at ht
  unfold legPhi
  rw [he]
  unfold phiInv
  change (r+θ)/(n:ℝ)+d/(n:ℝ)*Real.cos r = y
  unfold lift at ht
  field_simp
  linarith

def refinedLift {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (legPhi d n θ)
    (strictMono_of_deriv_pos (legPhi_positive hd hn θ))
    (fun y => ⟨phiInv hd n θ y, phiInv_inverse hd hn θ y⟩)

lemma legPhi_smooth (d : ℝ) (n : ℕ) (θ : ℝ) :
    ContDiff ℝ ⊤ (legPhi d n θ) := by
  unfold legPhi
  fun_prop

lemma legPhi_smooth_inverse {d : ℝ} (hd : d ∈ good) {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    ContDiff ℝ ⊤ (refinedLift hd hn θ).symm := by
  let e := (refinedLift hd hn θ).toHomeomorph
  change ContDiff ℝ ⊤ (e.symm : ℝ → ℝ)
  exact e.contDiff_symm_deriv
    (fun x => (by linarith [(denom_bounds hd ((n:ℝ)*x-θ)).1] : 0 < 1-d*Real.sin ((n:ℝ)*x-θ)).ne')
    (phi_space_deriv d hn θ) (legPhi_smooth d n θ)

end VirasoroCollapse
