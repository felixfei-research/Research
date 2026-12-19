import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
open Set MeasureTheory Filter ProbabilityTheory
namespace CaflischScalar

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

noncomputable def markProb (rate : ℝ) : ℝ := rate/(1+rate)
noncomputable def activityProb (rate guard : ℝ) : ℝ :=
  Real.exp (-guard)*((1+rate)*Real.exp (-rate))

/-- From the actual Poisson masses at 0 and 1 and independent empty
guard, derive the retained Bernoulli parameter and ghost/non-ghost weights. -/
theorem poisson_core_exact_activity {rate guard : ℝ} (hrate : 0<rate) (hguard : 0≤guard) :
    0<markProb rate ∧ markProb rate<1 ∧ 0<activityProb rate guard ∧
    ∀ b : Bool, Real.exp (-guard)*(if b then rate*Real.exp (-rate) else Real.exp (-rate)) =
      activityProb rate guard*bern (markProb rate) b := by
  have hd : 0<1+rate := by linarith
  have hp0 : 0<markProb rate := div_pos hrate hd
  have hp1 : markProb rate<1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨hp0,hp1,by unfold activityProb; positivity,?_⟩
  intro b
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,activityProb,bern,markProb]
  all_goals field_simp [hd.ne'] <;> ring

/-- Any real output on the two occupancy branches has the actual first
centered coefficient p(1−p)(u₁−u₀), without an assumed Gram identity. -/
theorem raw_centered_coin_expectation (p u₀ u₁ : ℝ) :
    bern p false*(-p)*u₀ + bern p true*(1-p)*u₁ =
      p*(1-p)*(u₁-u₀) := by simp [bern]; ring

theorem raw_centered_coin_norm (p : ℝ) :
    bern p false*(-p)^2+bern p true*(1-p)^2=p*(1-p) := by
  simp [bern]
  ring

theorem raw_centered_coin_mean (p : ℝ) :
    bern p false*(-p)+bern p true*(1-p)=0 := by
  simp [bern]
  ring

@[simp] theorem bern_total (p : ℝ) : bern p false+bern p true=1 := by simp [bern]

theorem absence_presence_redraw {p u : ℝ} (hp : p<1) :
    bern p true*u=(p/(1-p))*(bern p false*u) := by
  simp [bern]
  field_simp [sub_ne_zero.mpr hp.ne']
  <;> ring

end CaflischScalar
