import FA1FFrontStrongContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Filter MeasureTheory
open scoped Topology ENNReal Interval
noncomputable section
namespace FA1FFront

abbrev FrontCc := CompactlySupportedContinuousMap State ℝ

def ccAsObs (f : FrontCc) : FrontContinuumObs :=
  BoundedContinuousFunction.mkOfCompact ⟨f,f.continuous⟩

lemma ccAsObs_add (f g : FrontCc) : ccAsObs (f+g)=ccAsObs f+ccAsObs g := by ext x; rfl
lemma ccAsObs_smul (c : ℝ) (f : FrontCc) : ccAsObs (c • f)=c • ccAsObs f := by ext x; rfl

def frontTimeEval {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t : ℝ)
    (f : FrontContinuumObs) (x : State) : ℝ := actualFrontTime hq hQ t f x

lemma frontTimeEval_continuous {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : FrontContinuumObs) (x : State) :
    Continuous (fun t=>frontTimeEval hq hQ t f x) :=
  BoundedContinuousFunction.continuous_eval_const.comp (actual_front_time_continuous hq hQ f)

lemma frontTimeEval_abs_le {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t : ℝ)
    (f : FrontContinuumObs) (x : State) : |frontTimeEval hq hQ t f x|≤‖f‖ := by
  have H := (actualFrontTime hq hQ t f).norm_coe_le_norm x
  have H' : |frontTimeEval hq hQ t f x| ≤ ‖actualFrontTime hq hQ t f‖ := by
    simpa only [Real.norm_eq_abs] using H
  exact H'.trans (actual_markov_norm_le hq hQ _ f)

lemma frontTimeEval_semigroup {q s t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hs : 0≤s) (ht : 0≤t) (f : FrontContinuumObs) (x : State) :
    frontTimeEval hq hQ s (actualFrontOperator hq hQ ht f) x =
      frontTimeEval hq hQ (s+t) f x := by
  unfold frontTimeEval
  rw [actualFrontTime_nonneg hq hQ hs,actualFrontTime_nonneg hq hQ (add_nonneg hs ht),
    actualFrontOperator_semigroup]

def empiricalFunctional {q T : ℝ} (hq : 0≤q) (hQ : q≤1) (hT : 0<T) (x : State) :
    FrontCc →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f=> T⁻¹*(∫ s in 0..T,frontTimeEval hq hQ s (ccAsObs f) x)
      map_add' := by
        intro f g
        rw [ccAsObs_add]
        have H (s : ℝ) : frontTimeEval hq hQ s (ccAsObs f+ccAsObs g) x =
            frontTimeEval hq hQ s (ccAsObs f) x+frontTimeEval hq hQ s (ccAsObs g) x := by
          unfold frontTimeEval actualFrontTime
          rw [actual_markov_add]
          rfl
        simp_rw [H]
        rw [intervalIntegral.integral_add
          ((frontTimeEval_continuous hq hQ (ccAsObs f) x).intervalIntegrable _ _)
          ((frontTimeEval_continuous hq hQ (ccAsObs g) x).intervalIntegrable _ _),mul_add]
      map_smul' := by
        intro c f
        simp only [ccAsObs_smul,frontTimeEval,actualFrontTime,actual_markov_smul,
          BoundedContinuousFunction.smul_apply,smul_eq_mul,RingHom.id_apply]
        rw [intervalIntegral.integral_const_mul]
        ring }
  monotone' := by
    intro f g h
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT.le)
    apply intervalIntegral.integral_mono_on hT.le
      ((frontTimeEval_continuous hq hQ (ccAsObs f) x).intervalIntegrable _ _)
      ((frontTimeEval_continuous hq hQ (ccAsObs g) x).intervalIntegrable _ _)
    intro t _
    have H := actual_markov_positive hq hQ (le_max_left 0 t) (ccAsObs g-ccAsObs f)
      (fun y => sub_nonneg.mpr (h y)) x
    rw [actual_markov_sub] at H
    exact sub_nonneg.mp H

def frontEmpiricalLaw {q T : ℝ} (hq : 0≤q) (hQ : q≤1) (hT : 0<T) (x : State) :
    Measure State := RealRMK.rieszMeasure (empiricalFunctional hq hQ hT x)

lemma frontEmpirical_exact {q T : ℝ} (hq : 0≤q) (hQ : q≤1) (hT : 0<T) (x : State)
    (f : FrontContinuumObs) :
    (∫ y,f y ∂frontEmpiricalLaw hq hQ hT x) =
      T⁻¹*(∫ s in 0..T, frontTimeEval hq hQ s f x) := by
  have H := RealRMK.integral_rieszMeasure (empiricalFunctional hq hQ hT x) (front_Cc f)
  exact H

lemma frontEmpirical_probability {q T : ℝ} (hq : 0≤q) (hQ : q≤1) (hT : 0<T) (x : State) :
    IsProbabilityMeasure (frontEmpiricalLaw hq hQ hT x) := by
  have H := frontEmpirical_exact hq hQ hT x (1:FrontContinuumObs)
  have E (s : ℝ) : frontTimeEval hq hQ s 1 x=1 := by
    unfold frontTimeEval actualFrontTime
    rw [actual_markov_one]
    rfl
  simp_rw [E] at H
  rw [intervalIntegral.integral_const] at H
  have Q : (frontEmpiricalLaw hq hQ hT x).real Set.univ=1 := by
    simpa [integral_const,sub_zero,smul_eq_mul,hT.ne'] using H
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp Q⟩

lemma interval_shift_difference (f : ℝ→ℝ) (h : Continuous f) (s T : ℝ) :
    (∫ x in s..T+s,f x)-(∫ x in 0..T,f x) =
      (∫ x in T..T+s,f x)-(∫ x in 0..s,f x) := by
  have H := intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ:=volume) 0 s)
    (h.intervalIntegrable s (T+s))
  have H' := intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ:=volume) 0 T)
    (h.intervalIntegrable T (T+s))
  linarith only [H,H']

/-- The actual semigroup's empirical law is approximately stationary,
uniformly over the initial environment. -/
theorem frontEmpirical_stationarity_error {q T s : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hT : 0<T) (hs : 0≤s) (x : State) (f : FrontContinuumObs) :
    |(∫ y, actualFrontOperator hq hQ hs f y ∂frontEmpiricalLaw hq hQ hT x) -
      ∫ y,f y ∂frontEmpiricalLaw hq hQ hT x| ≤ (2*s*‖f‖)/T := by
  rw [frontEmpirical_exact,frontEmpirical_exact,← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hT.le)]
  let F := fun t=>frontTimeEval hq hQ t f x
  have Hc : Continuous F := frontTimeEval_continuous hq hQ f x
  have E : (∫ t in 0..T,frontTimeEval hq hQ t (actualFrontOperator hq hQ hs f) x) =
      ∫ t in s..T+s,F t := by
    have Hmove := intervalIntegral.integral_comp_add_right (a:=0) (b:=T) F s
    rw [zero_add] at Hmove
    rw [← Hmove]
    apply intervalIntegral.integral_congr
    intro t ht
    exact frontTimeEval_semigroup hq hQ ((Set.uIcc_of_le hT.le ▸ ht).1) hs f x
  rw [E,interval_shift_difference F Hc s T]
  have H (a : ℝ) : |∫ t in a..a+s,F t|≤‖f‖*s := by
    have Hc := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=F) (a:=a) (b:=a+s) (C:=‖f‖) (fun t _=>by
        simpa only [Real.norm_eq_abs] using frontTimeEval_abs_le hq hQ t f x)
    simpa [Real.norm_eq_abs,abs_of_nonneg hs] using Hc
  have HH := (abs_sub _ _).trans (add_le_add (H T) (by simpa using H 0))
  exact (mul_le_mul_of_nonneg_left HH (inv_nonneg.mpr hT.le)).trans_eq (by ring)

#print axioms frontEmpirical_stationarity_error
end FA1FFront
