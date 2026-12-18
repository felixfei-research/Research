import FA1FMarkedAttemptFiniteLimit
import Mathlib.Analysis.Normed.Group.Tannery
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront

/-- Mix the ordered clock-event coefficients by the rate-one survival
factor. Both successful and failed boundary attempts are counted in k. -/
def applyAttemptLaw (P : InteriorFlow) (q : ℝ) (f : MarkedFamily) (t : ℝ) (z : ℤ) : FrontObs :=
  Real.exp (-t) • (∑' k, attemptCoefficient P q f k t z)

lemma attempt_count_weights_summable (t C : ℝ) :
    Summable (fun k : ℕ => C*t^k/(k.factorial:ℝ)) := by
  have H := NormedSpace.expSeries_summable' (𝕂:=ℝ) t
  change Summable (fun k : ℕ => (k.factorial:ℝ)⁻¹ • t^k) at H
  simpa only [smul_eq_mul,inv_mul_eq_div, mul_div_assoc] using H.mul_left C

theorem actual_attempt_law_normalized {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (t : ℝ) (ht : 0≤t) (z : ℤ) (x : State) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (fun _=>1) t z x=1 := by
  let P := actualInteriorTime hq hQ
  have hN (s : ℝ) (hs : 0≤s) (f : FrontObs) : ‖P s f‖≤‖f‖ := by
    dsimp [P,actualInteriorTime]
    exact actual_interior_markov_norm_le hq hQ _ _
  have hU (s : ℝ) (hs : 0≤s) : P s 1 = 1 := actual_interior_markov_one hq hQ _
  have hS (s : ℝ) (hs : 0≤s) (c : ℝ) (f : FrontObs) : P s (c • f)=c • P s f :=
    actual_interior_markov_smul hq hQ _ c f
  have hC : Summable (fun k => attemptCoefficient P q (fun _=>1) k t z) :=
    (attempt_count_weights_summable t 1).of_norm_bounded
      (fun k=>attemptCoefficient_bound (actualInteriorTime_joint_continuous hq hQ) hN hq hQ
        zero_le_one _ (fun _=>by simp) k t ht z)
  unfold applyAttemptLaw
  change Real.exp (-t) * (BoundedContinuousFunction.evalCLM ℝ x : FrontObs →L[ℝ] ℝ)
    (∑' k, attemptCoefficient P q (fun _=>1) k t z) = _
  rw [ContinuousLinearMap.map_tsum _ hC]
  simp_rw [show ∀ k : ℕ, (BoundedContinuousFunction.evalCLM ℝ x : FrontObs →L[ℝ] ℝ)
      (attemptCoefficient P q (fun _=>1) k t z)=t^k/(k.factorial:ℝ) from fun k=>
    attemptCoefficient_one (actualInteriorTime_joint_continuous hq hQ) hU q k t ht z x hS]
  rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) t,← Real.exp_eq_exp_ℝ,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem attempt_law_finite_tendsto {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (f : MarkedFamily) (hf : ∀ z, ‖f z‖≤C) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    Tendsto (fun N=>applyAttemptLaw (finiteInteriorTime N q) q f t z) atTop
      (𝓝 (applyAttemptLaw (actualInteriorTime hq hQ) q f t z)) := by
  unfold applyAttemptLaw
  apply tendsto_const_nhds.smul
  exact tendsto_tsum_of_dominated_convergence (attempt_count_weights_summable t C)
    (fun k=>attemptCoefficient_finite_tendsto hq hQ hC f hf k t ht z)
    (Eventually.of_forall fun N k=>attemptCoefficient_bound
      (finiteInterior_joint_continuous N hq hQ) (finiteInteriorTime_norm_le N hq hQ)
      hq hQ hC f hf k t ht z)

def lowerDisplacementTest (x : ℝ) : MarkedFamily := fun z=>
  if (z:ℝ) ≤ x then 1 else 0

def trueMarkedLowerTail {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t threshold : ℝ) (x : State) : ℝ :=
  applyAttemptLaw (actualInteriorTime hq hQ) q (lowerDisplacementTest threshold) t 0 x

theorem trueMarkedLowerTail_limit {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (t : ℝ) (ht : 0≤t) (threshold : ℝ) (x : State) :
    Tendsto (fun N=>applyAttemptLaw (finiteInteriorTime N q) q (lowerDisplacementTest threshold) t 0 x)
      atTop (𝓝 (trueMarkedLowerTail hq hQ t threshold x)) := by
  have Hf (z : ℤ) : ‖lowerDisplacementTest threshold z‖≤1 := by
    unfold lowerDisplacementTest; split <;> simp
  exact (BoundedContinuousFunction.continuous_eval_const (x:=x)).continuousAt.tendsto.comp
    (attempt_law_finite_tendsto hq hQ zero_le_one _ Hf t ht 0)

#print axioms trueMarkedLowerTail_limit
#print axioms actual_attempt_law_normalized
end FA1FFront
