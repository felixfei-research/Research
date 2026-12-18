import LLLNormalizedLadder
import LLLPeriodized

namespace LLLCharge
noncomputable section

def diffOsc : ℕ → ℕ → ℝ → ℝ
  | 0, n, x => oscillator n x
  | k+1, n, x =>
    (if n=0 then 0 else oscStep (n-1)*diffOsc k (n-1) x) -
      oscStep n*diffOsc k (n+1) x

theorem diffOsc_hasDerivAt (k n : ℕ) (x : ℝ) :
    HasDerivAt (diffOsc k n) (diffOsc (k+1) n x) x := by
  induction k generalizing n with
  | zero => exact oscillator_derivative_all n x
  | succ k ih =>
    by_cases hn : n=0
    · subst n
      simp only [diffOsc,if_pos rfl]
      exact (hasDerivAt_const x (0:ℝ)).sub ((ih 1).const_mul _)
    · simp only [diffOsc,if_neg hn]
      exact ((ih (n-1)).const_mul _).sub ((ih (n+1)).const_mul _)

theorem actual_iterated_osc_derivative (k n : ℕ) :
    iteratedDeriv k (oscillator n) = diffOsc k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (diffOsc_hasDerivAt k n x).deriv

theorem oscEnvelope_mono {n N : ℕ} (h : n≤N) (x : ℝ) :
    oscEnvelopeConstant n * Real.exp (-oscEnvelopeRate n*x^2) ≤
      oscEnvelopeConstant N * Real.exp (-oscEnvelopeRate N*x^2) := by
  have h' : (n:ℝ) ≤ N := by exact_mod_cast h
  have ec : oscEnvelopeConstant n ≤ oscEnvelopeConstant N := by
    unfold oscEnvelopeConstant
    apply Real.sqrt_le_sqrt
    gcongr
  have er : oscEnvelopeRate N ≤ oscEnvelopeRate n := by
    unfold oscEnvelopeRate
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have E := mul_nonneg (sub_nonneg.mpr er) (sq_nonneg x)
  exact mul_le_mul ec (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right er (sq_nonneg x)])) (Real.exp_pos _).le (Real.sqrt_nonneg _)

theorem step_le {n N : ℕ} (h : n≤N) : oscStep n ≤ (N:ℝ)+1 := by
  have h' : (n:ℝ) ≤ N := by exact_mod_cast h
  have hn : (0:ℝ)≤N := Nat.cast_nonneg _
  unfold oscStep
  rw [← Real.sqrt_sq (by linarith : 0≤(N:ℝ)+1)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (N:ℝ)]

theorem uniform_oscillator_derivative_envelope (k n N : ℕ) (hn : n+k≤N) (x : ℝ) :
    |iteratedDeriv k (oscillator n) x| ≤ (2*((N:ℝ)+1))^k *
      (oscEnvelopeConstant N * Real.exp (-oscEnvelopeRate N*x^2)) := by
  rw [actual_iterated_osc_derivative]
  induction k generalizing n with
  | zero =>
    simpa [diffOsc] using (oscillator_abs_gaussian_envelope n x).trans
      (oscEnvelope_mono (show n≤N by omega) x)
  | succ k ih =>
    let A := (2*((N:ℝ)+1))^k *
      (oscEnvelopeConstant N * Real.exp (-oscEnvelopeRate N*x^2))
    have hA : 0≤A := by dsimp [A,oscEnvelopeConstant]; positivity
    have hb : |oscStep n*diffOsc k (n+1) x| ≤ ((N:ℝ)+1)*A := by
      rw [abs_mul,abs_of_nonneg (show 0 ≤ oscStep _ from Real.sqrt_nonneg _)]
      exact mul_le_mul (step_le (show n≤N by omega)) (ih (n+1) (by omega))
        (abs_nonneg _) (by positivity)
    have ha : |if n=0 then 0 else oscStep (n-1)*diffOsc k (n-1) x| ≤
        ((N:ℝ)+1)*A := by
      split
      · simpa using (mul_nonneg (by positivity : 0≤(N:ℝ)+1) hA)
      · rw [abs_mul,abs_of_nonneg (show 0 ≤ oscStep _ from Real.sqrt_nonneg _)]
        exact mul_le_mul (step_le (show n-1≤N by omega)) (ih (n-1) (by omega))
          (abs_nonneg _) (by positivity)
    rw [diffOsc]
    refine (abs_sub _ _).trans ((add_le_add ha hb).trans_eq ?_)
    dsimp [A]
    rw [pow_succ]
    ring

#print axioms uniform_oscillator_derivative_envelope
end
end LLLCharge
