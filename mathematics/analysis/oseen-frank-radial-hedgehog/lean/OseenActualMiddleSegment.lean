import OseenActualFirstSegment
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def middleA (T t:ℝ) := Real.exp ((t-T)/2)
def middleD (T t:ℝ) := middleA T t/2
def middleB (T t:ℝ) := 5*(middleA T t)^2/8
def middleScaledIntegrand (T t:ℝ) := Real.exp (T-t)*flatMean (middleA T t) (middleD T t) (middleB T t)
def middleC : ℝ := 25/36+1/120+281/800
def middleUpper (T t:ℝ) := -(7/16)*Real.exp (t-T)+middleC*Real.exp (2*(t-T))

theorem middleA_derivative (T t : ℝ) : HasDerivAt (middleA T) (middleD T t) t := by
  convert (((hasDerivAt_id t).sub_const T).div_const 2).exp using 1
  unfold middleD middleA; simp <;> ring

theorem middleScaledUpper (T t:ℝ) (ht:t≤T)
    (hmean:∀ a:ℝ,0≤a→a≤1→flatMean a (a/2) (5*a^2/8) ≤ -(7/16)*a^4+middleC*a^6) :
    middleScaledIntegrand T t ≤ middleUpper T t := by
  let a:=middleA T t
  have ha:0<a := Real.exp_pos _
  have ha1:a≤1 := by
    unfold a middleA
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (hmean a ha.le ha1) (Real.exp_pos (T-t)).le
  have he (n:ℕ) : Real.exp (T-t)*a^n=Real.exp (T-t+(t-T)/2*n) := by
    dsimp [a,middleA]
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1; ring
  calc
    _ ≤ Real.exp (T-t)*(-(7/16)*a^4+middleC*a^6) := h
    _ = -(7/16)*(Real.exp (T-t)*a^4)+middleC*(Real.exp (T-t)*a^6) := by ring
    _ = middleUpper T t := by rw [he,he]; unfold middleUpper; push_cast; ring_nf

theorem middleUpperIntegral (T:ℝ) (hT:32≤T) :
    (∫ t in 32..T,middleUpper T t) ≤ 1/10+(7/16)*Real.exp (32-T) := by
  have hF (x:ℝ) : HasDerivAt (fun t => Real.exp (t-T)) (Real.exp (x-T)) x := by
    convert ((hasDerivAt_id x).sub_const T).exp using 1; simp
  have hG (x:ℝ) : HasDerivAt (fun t => Real.exp (2*(t-T))/2) (Real.exp (2*(x-T))) x := by
    convert ((((hasDerivAt_id x).sub_const T).const_mul 2).exp).div_const 2 using 1
    simp <;> ring
  have h1 := integral_eq_sub_of_hasDerivAt (a:=32) (b:=T) (fun x _ => hF x)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have h2 := integral_eq_sub_of_hasDerivAt (a:=32) (b:=T) (fun x _ => hG x)
    (by apply Continuous.intervalIntegrable; fun_prop)
  unfold middleUpper
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h1,h2]
  simp only [sub_self,Real.exp_zero,mul_zero]
  have hC:0≤middleC := by norm_num [middleC]
  have hpos := mul_nonneg hC (div_nonneg (Real.exp_pos (2*(32-T))).le (by norm_num : 0≤(2:ℝ)))
  norm_num [middleC] at *
  nlinarith only [hpos]

theorem middleScaledIntegralUpper (T:ℝ) (hT:32≤T)
    (hmean:∀ a:ℝ,0≤a→a≤1→flatMean a (a/2) (5*a^2/8) ≤ -(7/16)*a^4+middleC*a^6) :
    (∫ t in 32..T,middleScaledIntegrand T t) ≤ 1/10+(7/16)*Real.exp (32-T) := by
  let f := middleScaledIntegrand T
  have hfm : Measurable f := by
    let TD : TimeData := ⟨middleA T,middleD T,middleB T,fun _ => 0⟩
    have hTD : MeasurableTimeData TD := by
      constructor
      · change Measurable (fun x => middleA T x); unfold middleA; fun_prop
      · change Measurable (fun x => middleD T x); unfold middleD middleA; fun_prop
      · change Measurable (fun x => middleB T x); unfold middleB middleA; fun_prop
      · exact measurable_const
    exact (by fun_prop : Measurable (fun t:ℝ=>Real.exp (T-t))).mul (flatMeanTime_measurable TD hTD)
  have hfi : IntervalIntegrable f volume 32 T := by
    apply boundedAngularIntegrable _ (Real.exp (T-32)*flatBound 1) 32 T hT hfm
    intro t ht
    have ha : 0<middleA T t := Real.exp_pos _
    have ha1 : middleA T t≤1 := by unfold middleA; rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [ht.2])
    have hd : 0≤middleD T t := div_nonneg ha.le (by norm_num)
    have hd1 : middleD T t≤1 := by unfold middleD; linarith only [ha1]
    have hb : 0≤middleB T t := by unfold middleB; positivity
    have hb1 : middleB T t≤1 := by
      have hs : (middleA T t)^2≤1 := by nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha1), ha1]
      unfold middleB; linarith only [hs]
    have hF := flatMean_bound (middleA T t) (middleD T t) (middleB T t) (flatBound 1) (flatBound_nonneg _) (actualFlatBound 1 _ _ _ · (by norm_num)
      (by rwa [abs_of_pos ha]) (by rwa [abs_of_nonneg hd]) (by rwa [abs_of_nonneg hb]))
    change |Real.exp (T-t)*flatMean (middleA T t) (middleD T t) (middleB T t)|≤_
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [ht.1])) hF (abs_nonneg _) (Real.exp_pos _).le
  have hgc : Continuous (middleUpper T) := by unfold middleUpper; fun_prop
  have h := intervalIntegral.integral_mono_on hT hfi (hgc.intervalIntegrable (μ:=volume) 32 T) (fun t ht => middleScaledUpper T t ht.2 hmean)
  exact h.trans (middleUpperIntegral T hT)

#print axioms middleA_derivative
#print axioms middleScaledIntegralUpper
end OseenRecovery
