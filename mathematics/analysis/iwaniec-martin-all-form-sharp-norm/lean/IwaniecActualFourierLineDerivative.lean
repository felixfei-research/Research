import IwaniecActualFrequencyProperties

/-! Actual real and imaginary Fourier derivative identities on a
coordinate line. Compact support gives genuine FTC on a finite interval,
and the cosine/sine product derivative yields the exact 2π frequency
factor with no Fourier multiplier assertion assumed. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]

theorem actual_compact_line_derivative_integral_zero (f g : ℝ→E) (c : ℝ) (hc : 0≤c)
    (hD : ∀ t,HasDerivAt f (g t) t) (hg : Continuous g)
    (hZero : ∀ t,c≤|t|→f t=0∧g t=0) :
    (∫ t,g t)=0 := by
  have hEq : g=(Ioc (-c) c).indicator g := by
    funext t
    by_cases ht : t∈Ioc (-c) c
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      apply (hZero t _).2
      have he : t≤ -c∨c<t := by
        simp only [mem_Ioc,not_and_or,not_lt,not_le] at ht
        exact ht
      rcases he with h|h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · exact h.le.trans (le_abs_self _)
  have hInterval : (∫ t in (-c)..c,g t)=f c-f (-c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t) (hg.intervalIntegrable _ _)
  have h1 := (hZero c (by rw [abs_of_nonneg hc])).1
  have h2 := (hZero (-c) (by simpa [abs_neg,abs_of_nonneg hc])).1
  calc
    _ =∫ t,(Ioc (-c) c).indicator g t := congrArg (fun q : ℝ→E=>∫ t,q t) hEq
    _ =∫ t in Ioc (-c) c,g t := integral_indicator measurableSet_Ioc
    _ =∫ t in (-c)..c,g t := (intervalIntegral.integral_of_le (by linarith)).symm
    _ =0 := by rw [hInterval,h1,h2,sub_self]

theorem actual_compact_line_weight_integrable (f : ℝ→E) (w : ℝ→ℝ) (c : ℝ)
    (hF : Continuous f) (hW : Continuous w) (hZero : ∀ t,c≤|t|→f t=0) :
    Integrable (fun t=>w t • f t) := by
  apply (hW.smul hF).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a:=-c) (b:=c))
  intro t ht
  have he : c≤|t| := by
    rw [mem_Icc,not_and_or,not_le,not_le] at ht
    rcases ht with h|h
    · exact (by linarith only [h] : c≤ -t).trans (neg_le_abs _)
    · exact h.le.trans (le_abs_self _)
  rw [hZero t he,smul_zero]

theorem actual_compact_line_trig_Fourier_derivative (f g : ℝ→E) (c q a : ℝ) (hc : 0≤c)
    (hD : ∀ t,HasDerivAt f (g t) t) (hg : Continuous g)
    (hZero : ∀ t,c≤|t|→f t=0∧g t=0) :
    (∫ t,Real.cos (a+q*t) • g t)=q • (∫ t,Real.sin (a+q*t) • f t) ∧
    (∫ t,Real.sin (a+q*t) • g t)= -q • (∫ t,Real.cos (a+q*t) • f t) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t=>(hD t).continuousAt
  have hPhase (t : ℝ) : HasDerivAt (fun s : ℝ=>a+q*s) q t := by
    simpa using ((hasDerivAt_id t).const_mul q).const_add a
  have hcC : Continuous (fun t : ℝ=>Real.cos (a+q*t)) := by fun_prop
  have hsC : Continuous (fun t : ℝ=>Real.sin (a+q*t)) := by fun_prop
  have hICg := actual_compact_line_weight_integrable g _ c hg hcC (fun t ht=>(hZero t ht).2)
  have hISg := actual_compact_line_weight_integrable g _ c hg hsC (fun t ht=>(hZero t ht).2)
  have hICf := actual_compact_line_weight_integrable f _ c hf hcC (fun t ht=>(hZero t ht).1)
  have hISf := actual_compact_line_weight_integrable f _ c hf hsC (fun t ht=>(hZero t ht).1)
  have hC := actual_compact_line_derivative_integral_zero
    (fun t=>Real.cos (a+q*t) • f t)
    (fun t=>Real.cos (a+q*t) • g t+(-Real.sin (a+q*t)*q) • f t) c hc
    (fun t=>(hPhase t).cos.smul (hD t)) (by fun_prop)
    (fun t ht=>by obtain ⟨h1,h2⟩ := hZero t ht; simp [h1,h2])
  have hS := actual_compact_line_derivative_integral_zero
    (fun t=>Real.sin (a+q*t) • f t)
    (fun t=>Real.sin (a+q*t) • g t+(Real.cos (a+q*t)*q) • f t) c hc
    (fun t=>(hPhase t).sin.smul (hD t)) (by fun_prop)
    (fun t ht=>by obtain ⟨h1,h2⟩ := hZero t ht; simp [h1,h2])
  have hEq1 (t : ℝ) : (-Real.sin (a+q*t)*q) • f t= -q • (Real.sin (a+q*t) • f t) := by
    rw [smul_smul]
    congr 1
    ring
  have hEq2 (t : ℝ) : (Real.cos (a+q*t)*q) • f t=q • (Real.cos (a+q*t) • f t) := by
    rw [smul_smul,mul_comm]
  simp_rw [hEq1] at hC
  simp_rw [hEq2] at hS
  have hI1 : Integrable (fun t=>-q • (Real.sin (a+q*t) • f t)) := Integrable.smul (-q) hISf
  have hI2 : Integrable (fun t=>q • (Real.cos (a+q*t) • f t)) := Integrable.smul q hICf
  rw [integral_add hICg hI1,integral_smul] at hC
  rw [integral_add hISg hI2,integral_smul] at hS
  constructor
  · rw [neg_smul,←sub_eq_add_neg] at hC
    exact sub_eq_zero.mp hC
  · rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hS

#print axioms IwaniecMartin.actual_compact_line_derivative_integral_zero
#print axioms IwaniecMartin.actual_compact_line_weight_integrable
#print axioms IwaniecMartin.actual_compact_line_trig_Fourier_derivative
end IwaniecMartin
