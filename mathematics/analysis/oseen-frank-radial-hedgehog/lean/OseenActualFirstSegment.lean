import OseenActualQuadraticMean
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

def firstA (T t:ℝ) := Real.exp ((t-T)/2)*(t/32)
def firstD (T t:ℝ) := Real.exp ((t-T)/2)*(t/64+1/32)
def firstB (T t:ℝ) := 5*(firstA T t)^2/8
def firstScaledIntegrand (T t:ℝ) := Real.exp (T-t)*flatMean (firstA T t) (firstD T t) (firstB T t)
def firstQuadratic (t:ℝ) := 4/32^2-2*t/32^2

theorem firstA_derivative (T t : ℝ) : HasDerivAt (firstA T) (firstD T t) t := by
  have hex : HasDerivAt (fun x => Real.exp ((x-T)/2)) (Real.exp ((t-T)/2)/2) t := by
    convert (((hasDerivAt_id t).sub_const T).div_const 2).exp using 1
    simp; ring
  convert hex.mul ((hasDerivAt_id t).div_const 32) using 1
  unfold firstD
  simp; ring

theorem firstQuadraticScaled (T t : ℝ) :
    Real.exp (T-t)*(4*(firstD T t)^2-6*(firstA T t)*(firstD T t)+2*(firstA T t)^2) = firstQuadratic t := by
  have he : Real.exp (T-t)*Real.exp ((t-T)/2)^2 = 1 := by
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    convert Real.exp_zero using 1
    ring
  unfold firstA firstD firstQuadratic
  calc
    _ = (Real.exp (T-t)*Real.exp ((t-T)/2)^2)*(4/32^2-2*t/32^2) := by ring
    _ = _ := by rw [he]; simp

theorem firstSegmentError (T t : ℝ) (ht:t∈Icc (0:ℝ) 32)
    (hsmall : 2*Real.exp ((32-T)/2)≤1) :
    |firstScaledIntegrand T t-firstQuadratic t|≤1600*Real.exp (32-T) := by
  let e := Real.exp ((t-T)/2)
  have hepos : 0<e := Real.exp_pos _
  have ha : 0≤firstA T t := mul_nonneg hepos.le (div_nonneg ht.1 (by norm_num))
  have hd : 0≤firstD T t := mul_nonneg hepos.le (by linarith only [ht.1])
  have hq : |firstA T t|+|firstD T t|≤2*e := by
    rw [abs_of_nonneg ha,abs_of_nonneg hd]
    change e*(t/32)+e*(t/64+1/32)≤2*e
    have h := mul_le_mul_of_nonneg_left (show t/32+(t/64+1/32)≤2 by linarith only [ht.2]) hepos.le
    nlinarith only [h]
  have he : e≤Real.exp ((32-T)/2) := Real.exp_le_exp.mpr (by linarith only [ht.2])
  have hq1 : |firstA T t|+|firstD T t|≤1 := hq.trans ((mul_le_mul_of_nonneg_left he (by norm_num : 0≤(2:ℝ))).trans hsmall)
  have hF := flatMeanQuadraticError (firstA T t) (firstD T t) hq1
  have hwpos := Real.exp_pos (T-t)
  have heq : firstScaledIntegrand T t-firstQuadratic t =
    Real.exp (T-t)*(flatMean (firstA T t) (firstD T t) (5*(firstA T t)^2/8)-
      (4*(firstD T t)^2-6*(firstA T t)*(firstD T t)+2*(firstA T t)^2)) := by
    unfold firstScaledIntegrand firstB
    rw [←firstQuadraticScaled T t]
    ring
  rw [heq,abs_mul,abs_of_pos hwpos]
  have hq4 := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hq 4
  calc
    _ ≤ Real.exp (T-t)*(100*(|firstA T t|+|firstD T t|)^4) := mul_le_mul_of_nonneg_left hF hwpos.le
    _ ≤ Real.exp (T-t)*(100*(2*e)^4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq4 (by norm_num)) hwpos.le
    _ = 1600*Real.exp (t-T) := by
      dsimp [e]
      have he : Real.exp (T-t)*Real.exp ((t-T)/2)^4=Real.exp (t-T) := by
        rw [show (4:ℕ)=2+2 by norm_num,pow_add,pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
        congr 1; ring
      calc
        _ = 1600*(Real.exp (T-t)*Real.exp ((t-T)/2)^4) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht.2])) (by norm_num)

theorem firstScaledIntegralUpper (T:ℝ) (hsmall:2*Real.exp ((32-T)/2)≤1) :
    (∫ t in 0..32,firstScaledIntegrand T t) ≤ -(7/8)+51200*Real.exp (32-T) := by
  let f := firstScaledIntegrand T
  let g := fun t => firstQuadratic t+1600*Real.exp (32-T)
  have hfmeas : Measurable f := by
    let TD : TimeData := ⟨firstA T,firstD T,firstB T,fun _ => 0⟩
    have hTD : MeasurableTimeData TD := by
      constructor
      · change Measurable (fun x => firstA T x)
        unfold firstA; fun_prop
      · change Measurable (fun x => firstD T x)
        unfold firstD; fun_prop
      · change Measurable (fun x => firstB T x)
        unfold firstB firstA; fun_prop
      · exact measurable_const
    exact (by fun_prop : Measurable (fun t : ℝ=>Real.exp (T-t))).mul (flatMeanTime_measurable TD hTD)
  have hg : Continuous g := by dsimp [g,firstQuadratic]; fun_prop
  have hfi : IntervalIntegrable f volume 0 32 := by
    apply boundedAngularIntegrable _ (1+1600*Real.exp (32-T)) 0 32 (by norm_num) hfmeas
    intro t ht
    have hquad : |firstQuadratic t|≤1 := abs_le.mpr (by constructor <;> unfold firstQuadratic <;> linarith only [ht.1,ht.2])
    have he := firstSegmentError T t ht hsmall
    have heq : f t=(firstScaledIntegrand T t-firstQuadratic t)+firstQuadratic t := by dsimp [f]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [he,hquad])
  have hpoint : ∀ t∈Icc (0:ℝ) 32,f t≤g t := by
    intro t ht
    have he := (abs_le.mp (firstSegmentError T t ht hsmall)).2
    dsimp [f,g]; linarith only [he]
  have hI := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤32) hfi (hg.intervalIntegrable (μ:=volume) 0 32) hpoint
  have hG : (∫ t in 0..32,g t) = -(7/8)+51200*Real.exp (32-T) := by
    have hc : Continuous firstQuadratic := by unfold firstQuadratic; fun_prop
    dsimp [g]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable (μ:=volume) 0 32) intervalIntegral.intervalIntegrable_const]
    unfold firstQuadratic
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const]
    have hF : (∫ t in (0:ℝ)..32,2*t/32^2)=(2/32^2)*(∫ t in (0:ℝ)..32,t) := by
      calc
        _ = ∫ t in (0:ℝ)..32,(2/32^2)*t := by apply intervalIntegral.integral_congr; intro t _; ring
        _ = _ := intervalIntegral.integral_const_mul _ _
    rw [hF]
    have hlin : (∫ t in (0:ℝ)..32,t)=512 := by
      norm_num
    rw [hlin]
    norm_num [smul_eq_mul]
    <;> ring
  rwa [hG] at hI

#print axioms firstA_derivative
#print axioms firstScaledIntegralUpper
end OseenRecovery
