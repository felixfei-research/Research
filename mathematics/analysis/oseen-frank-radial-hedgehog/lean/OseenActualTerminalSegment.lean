import OseenActualMiddleSegment
open Real Set MeasureTheory intervalIntegral Filter
open scoped Topology
noncomputable section
namespace OseenRecovery

def transitionB (T γ t:ℝ) := 5/8-(t-T)/(16*γ)
def transitionScaled (T γ t:ℝ) := Real.exp (T-t)*flatMean 1 0 (transitionB T γ t)
def lastScaled (T t:ℝ) := Real.exp (T-t)*flatMean 1 0 (9/16)

theorem transitionB_bounds (T γ t : ℝ) (hγ:0<γ) (ht:t∈Icc T (T+γ)) :
    9/16≤transitionB T γ t ∧ transitionB T γ t≤5/8 := by
  have hpos : 0<16*γ := by positivity
  have h0 : 0≤(t-T)/(16*γ) := div_nonneg (by linarith only [ht.1]) hpos.le
  have h1 : (t-T)/(16*γ)≤1/16 := (div_le_iff₀ hpos).2 (by linarith only [ht.2])
  unfold transitionB
  constructor <;> linarith only [h0,h1]

theorem transitionB_derivative (T γ t:ℝ) :
    HasDerivAt (transitionB T γ) (-1/(16*γ)) t := by
  convert (hasDerivAt_const t (5/8:ℝ)).sub (((hasDerivAt_id t).sub_const T).div_const (16*γ)) using 1
  simp; ring

theorem transitionScaled_bound (T γ t:ℝ) (hγ:0<γ) (ht:t∈Icc T (T+γ)) :
    |transitionScaled T γ t|≤flatBound 1 := by
  have hb := transitionB_bounds T γ t hγ ht
  have hb0 : 0≤transitionB T γ t := by linarith only [hb.1]
  have hb1 : |transitionB T γ t|≤1 := by rw [abs_of_nonneg hb0]; linarith only [hb.2]
  have hF := flatMean_bound 1 0 (transitionB T γ t) (flatBound 1) (flatBound_nonneg _)
    (actualFlatBound 1 1 0 (transitionB T γ t) · (by norm_num) (by norm_num) (by norm_num) hb1)
  unfold transitionScaled
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (T-t)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [ht.1])
  simpa using mul_le_mul he hF (abs_nonneg _) (by norm_num : 0≤(1:ℝ))

theorem transitionScaledIntegralUpper (T γ:ℝ) (hγ:0<γ) :
    (∫ t in T..T+γ,transitionScaled T γ t)≤flatBound 1*γ := by
  let TD : TimeData := ⟨fun _=>1,fun _=>0,transitionB T γ,fun _=>0⟩
  have hTD : MeasurableTimeData TD := by
    constructor
    · exact measurable_const
    · exact measurable_const
    · change Measurable (fun x=>transitionB T γ x); unfold transitionB; fun_prop
    · exact measurable_const
  have hm : Measurable (transitionScaled T γ) :=
    (by fun_prop : Measurable (fun t:ℝ=>Real.exp (T-t))).mul (flatMeanTime_measurable TD hTD)
  have hle : T≤T+γ := by linarith
  have hi := boundedAngularIntegrable (transitionScaled T γ) (flatBound 1) T (T+γ) hle hm (fun t ht => transitionScaled_bound T γ t hγ ht)
  have h := intervalIntegral.integral_mono_on hle hi intervalIntegral.intervalIntegrable_const
    (fun t ht => (le_abs_self _).trans (transitionScaled_bound T γ t hγ ht))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  nlinarith only [h]

theorem expShiftIntegrable (T A : ℝ) : IntegrableOn (fun t=>Real.exp (T-t)) (Ioi A) volume := by
  have hi := exp_neg_integrableOn_Ioi A (by norm_num : 0<(1:ℝ))
  have h := hi.const_mul (Real.exp T)
  simpa [←Real.exp_add,sub_eq_add_neg] using h

theorem expShiftIntegral (T A : ℝ) : (∫ t in Ioi A,Real.exp (T-t))=Real.exp (T-A) := by
  have hderiv (x : ℝ) : HasDerivAt (fun t=>-Real.exp (T-t)) (Real.exp (T-x)) x := by
    convert (((hasDerivAt_const x T).sub (hasDerivAt_id x)).exp).neg using 1
    simp [Pi.sub_apply] <;> ring
  have hlim : Tendsto (fun t:ℝ=>-Real.exp (T-t)) atTop (𝓝 (0:ℝ)) := by
    have he := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp T)
    have h := he.neg
    simpa [←Real.exp_add,sub_eq_add_neg] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>hderiv x) (expShiftIntegrable T A) hlim
  simpa using h

theorem lastScaledIntegralUpper (T γ:ℝ) (hγ:0≤γ) (hlast:flatMean 1 0 (9/16)<13/50) :
    (∫ t in Ioi (T+γ),lastScaled T t)≤13/50 := by
  unfold lastScaled
  rw [MeasureTheory.integral_mul_const,expShiftIntegral]
  have he : Real.exp (T-(T+γ))≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ Real.exp (T-(T+γ))*(13/50) := mul_le_mul_of_nonneg_left hlast.le (Real.exp_pos _).le
    _ ≤ 1*(13/50) := mul_le_mul_of_nonneg_right he (by norm_num)
    _ = _ := by ring

#print axioms transitionB_derivative
#print axioms transitionScaledIntegralUpper
#print axioms lastScaledIntegralUpper
end OseenRecovery
