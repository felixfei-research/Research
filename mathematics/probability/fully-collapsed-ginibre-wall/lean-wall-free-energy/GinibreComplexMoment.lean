import GinibreWordLimit

namespace GinibreWall
open Matrix Filter
open scoped Topology BigOperators

theorem shiftWord_append (n : ℕ) (w v : List Bool) :
    shiftWord n (w ++ v) = shiftWord n w * shiftWord n v := by
  induction w with
  | nil => simp [shiftWord]
  | cons p w ih => simp [shiftWord,ih,Matrix.mul_assoc]

noncomputable def moment (w : List Bool) : ℂ :=
  if displacement w = 0 then (radialMoment w.length : ℂ) else 0

theorem shiftWord_trace_complex_limit (w : List Bool) :
    Tendsto (fun n : ℕ => (shiftWord n w).trace / (n:ℂ)) atTop (𝓝 (moment w)) := by
  have he (n : ℕ) : ((shiftWord n w).trace.re : ℂ) = (shiftWord n w).trace := by
    by_cases hb : displacement w = 0
    · rw [shiftWord_trace_of_balanced _ _ hb]
      simp_rw [← realWordWeight_cast, ← Complex.ofReal_sum, Complex.ofReal_re]
    · simp [shiftWord_trace_of_unbalanced _ _ hb]
  have lim := (Complex.continuous_ofReal.tendsto _).comp (shiftWord_trace_limit w)
  have hfun : (fun n : ℕ => ((shiftWord n w).trace.re / n : ℝ) : ℕ → ℝ) =
      (fun n => (shiftWord n w).trace.re / n) := rfl
  change Tendsto (fun n : ℕ => (( (shiftWord n w).trace.re / n : ℝ):ℂ)) atTop
    (𝓝 ((if displacement w = 0 then radialMoment w.length else 0 : ℝ):ℂ)) at lim
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, he, moment, apply_ite,
    Complex.ofReal_zero] using lim

theorem finite_word_trace_limit {ι : Type*} [Fintype ι]
    (w : ι → List Bool) (a : ι → ℕ → ℂ) (b : ι → ℂ)
    (ha : ∀ i, Tendsto (a i) atTop (𝓝 (b i))) :
    Tendsto (fun n : ℕ => (∑ i, a i n • shiftWord n (w i)).trace / (n:ℂ)) atTop
      (𝓝 (∑ i, b i * moment (w i))) := by
  have e (n : ℕ) : (∑ i, a i n • shiftWord n (w i)).trace / (n:ℂ) =
      ∑ i, a i n * ((shiftWord n (w i)).trace / (n:ℂ)) := by
    rw [Matrix.trace_sum, Finset.sum_div]
    simp_rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  simp_rw [e]
  exact tendsto_finset_sum _ (fun i _ => (ha i).mul (shiftWord_trace_complex_limit (w i)))

#print axioms shiftWord_trace_complex_limit
#print axioms finite_word_trace_limit
end GinibreWall
