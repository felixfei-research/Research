import FA1FGeneralMarkedTest
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FFront

lemma boundaryObs_translate (q : ℝ) (f : MarkedFamily) (a z : ℤ) :
    boundaryObs q (fun j=>f (a+j)) z = boundaryObs q f (a+z) := by
  ext x
  rw [boundaryObs_exact,boundaryObs_exact]
  simp [add_assoc]

lemma attemptCoefficient_translate (P : InteriorFlow) (q : ℝ) (f : MarkedFamily)
    (a : ℤ) (k : ℕ) (t : ℝ) (z : ℤ) :
    attemptCoefficient P q (fun j=>f (a+j)) k t z =
      attemptCoefficient P q f k t (a+z) := by
  induction k generalizing t z with
  | zero => rfl
  | succ k ih =>
    have E (s : ℝ) : attemptCoefficient P q (fun j=>f (a+j)) k (t-s) =
        (fun r=>attemptCoefficient P q f k (t-s) (a+r)) := funext fun r=>ih (t-s) r
    simp only [attemptCoefficient,E,boundaryObs_translate]

lemma applyAttemptLaw_translate (P : InteriorFlow) (q : ℝ) (f : MarkedFamily)
    (a : ℤ) (t : ℝ) (z : ℤ) :
    applyAttemptLaw P q (fun j=>f (a+j)) t z = applyAttemptLaw P q f t (a+z) := by
  simp only [applyAttemptLaw,attemptCoefficient_translate]

def upperDisplacementTest (x : ℝ) : MarkedFamily := fun z=>
  if x≤(z:ℝ) then 1 else 0

def finitePhysicalFrontUpperTail (N : ℕ) (q t x : ℝ) (u : FiniteState N) : ℝ :=
  Real.exp (-(t*(N+1))) * ∑' k : ℕ, (t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * (if x≤((markedTrace u a).2:ℝ) then 1 else 0)

lemma finite_upper_tail_chernoff (N : ℕ) {q lam t : ℝ} (x : ℝ) (u : FiniteState N)
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hlam : 0≤lam) :
    finitePhysicalFrontUpperTail N q t x u ≤ Real.exp (-lam*x)*finiteTiltSemigroup N q lam t 1 u := by
  unfold finitePhysicalFrontUpperTail
  rw [finiteTilt_actual_poisson_paths]
  simp only [Pi.one_apply,mul_one]
  rw [← mul_assoc,mul_comm (Real.exp (-lam*x)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← tsum_mul_left]
  let A (k : ℕ) := (t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * (if x≤((markedTrace u a).2:ℝ) then 1 else 0)
  let B (k : ℕ) := Real.exp (-lam*x)*((t*(N+1))^k/(k.factorial:ℝ) *
    ∑ a : Fin k→FrontAction N, traceProb q a * Real.exp (lam*((markedTrace u a).2:ℝ)))
  change ∑' k, A k ≤ ∑' k, B k
  have hB : Summable B := (tiltOne_summable N q lam t u).mul_left _
  have hA (k : ℕ) : 0≤A k := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    exact mul_nonneg (Finset.prod_nonneg fun i _ => actionLaw_nonneg N hq hQ (a i))
       (by split <;> norm_num)
  have HAB (k : ℕ) : A k ≤ B k := by
    dsimp [A,B]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => actionLaw_nonneg N hq hQ (a i))
    split
    · rename_i h
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left h hlam]
    · positivity
  exact Summable.tsum_le_tsum HAB (Summable.of_nonneg_of_le hA HAB hB) hB

lemma upperDisplacementTest_norm (r : ℝ) (z : ℤ) : ‖upperDisplacementTest r z‖≤1 := by
  unfold upperDisplacementTest
  split <;> simp

lemma finite_exact_attempt_upper_tail {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (N : ℕ) (t : ℝ) (ht : 0≤t) (r : ℝ) (x : State) :
    applyAttemptLaw (finiteInteriorTime N q) q (upperDisplacementTest r) t 0 x =
      finitePhysicalFrontUpperTail N q t r (restrictState N x) := by
  rw [finite_exact_attempt_general_test hq hQ N t ht (upperDisplacementTest r) zero_le_one
    (upperDisplacementTest_norm r),fullMarkedExp_poisson_words]
  simp only [sampleMarkedFamily_apply,zero_add]
  unfold finitePhysicalFrontUpperTail
  congr 1
  apply tsum_congr
  intro k
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  unfold upperDisplacementTest
  split <;> rfl

theorem actual_right_front_upper_tail {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t : ℝ) (ht : 0≤t)
    (r : ℝ) (x : State) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (upperDisplacementTest r) t 0 x ≤
      Real.exp (2*t-r) := by
  have T := ((BoundedContinuousFunction.continuous_eval_const (x:=x)).tendsto _).comp
    (attempt_law_finite_tendsto hq hQ zero_le_one _ (upperDisplacementTest_norm r) t ht 0)
  apply le_of_tendsto T
  apply Eventually.of_forall
  intro N
  change applyAttemptLaw (finiteInteriorTime N q) q (upperDisplacementTest r) t 0 x ≤ _
  rw [finite_exact_attempt_upper_tail hq hQ N t ht]
  apply (finite_upper_tail_chernoff N (lam:=1) r _ hq hQ ht zero_le_one).trans
  have H := tilt_one_norm_bound N hq hQ (lam:=1) (by norm_num) ht (restrictState N x)
  simp only [abs_one,mul_one] at H
  refine (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms actual_right_front_upper_tail
end FA1FFront
