import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
The upper square-root rate in §3 of the actual zero-temperature SK–Pankov
manuscript, from its density ratios, tanh barrier, and two contact identities.
The Cauchy–Schwarz lower energy is proved by integrating a square on the
literal interval [0,1/G]. The exponential tail integral is computed, not
assumed. The density ratio and PDE barrier themselves are not proved here.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace SKPankovContact

/-- The actual interval Cauchy–Schwarz estimate used for both m and A.
Prove the estimate directly by completing the square and use oriented FTC
to identify the integral of D with the jump of F. -/
theorem interval_energy_ge_of_derivative_jump (F D : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (hD : Continuous D) (hDeriv : ∀ x, HasDerivAt F (D x) x) :
    (F b - F a) ^ 2 ≤ (b - a) * (∫ x in a..b, D x ^ 2) := by
  let J : ℝ := ∫ x in a..b, D x
  let V : ℝ := ∫ x in a..b, D x ^ 2
  let len : ℝ := b - a
  have hlen : 0 < len := sub_pos.mpr hab
  let c : ℝ := J / len
  have hc : c * len = J := div_mul_cancel₀ J hlen.ne'
  have hInt : IntervalIntegrable D volume a b := hD.intervalIntegrable a b
  have hSq : IntervalIntegrable (fun x => D x ^ 2) volume a b := (hD.pow 2).intervalIntegrable a b
  have hMult : IntervalIntegrable (fun x => (2 * c) * D x) volume a b := hInt.const_mul _
  have hPoly :
      (∫ x in a..b, (D x - c) ^ 2) = V - (2 * c) * J + c ^ 2 * len := by
    calc
      _ = ∫ x in a..b, (D x ^ 2 - (2 * c) * D x) + c ^ 2 :=
        congrArg (fun g : ℝ → ℝ => ∫ x in a..b, g x) (funext fun _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add (hSq.sub hMult) intervalIntegrable_const,
          intervalIntegral.integral_sub hSq hMult, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        change V - (2 * c) * J + len * c ^ 2 = _
        ring
  have hRaw : 0 ≤ ∫ x in a..b, (D x - c) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  rw [hPoly] at hRaw
  have hn : 0 ≤ V - (2 * c) * J + c ^ 2 * len := hRaw
  have hTimes := mul_nonneg hn hlen.le
  have hAlgebra : (V - (2 * c) * J + c ^ 2 * len) * len = len * V - J ^ 2 := by
    calc
      _ = len * V - 2 * (c * len) * J + (c * len) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  rw [hAlgebra] at hTimes
  have hFTC : J = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x) hInt
  rw [← hFTC]
  exact sub_nonneg.mp hTimes

/-- Lower bound the actual full weighted L² moment by a local interval
moment under the real density floor. -/
theorem weighted_energy_ge_on_interval (p D : ℝ → ℝ) {a b q : ℝ}
    (hab : a ≤ b) (hD : Continuous D) (hp : ∀ x, 0 ≤ p x)
    (hLocal : ∀ x ∈ Icc a b, q ≤ p x)
    (hGlobal : Integrable (fun x => p x * D x ^ 2)) :
    q * (∫ x in a..b, D x ^ 2) ≤ ∫ x : ℝ, p x * D x ^ 2 := by
  have hSmall : IntervalIntegrable (fun x => q * D x ^ 2) volume a b :=
    ((hD.pow 2).intervalIntegrable a b).const_mul q
  have hBig : IntervalIntegrable (fun x => p x * D x ^ 2) volume a b := hGlobal.intervalIntegrable
  calc
    _ = ∫ x in a..b, q * D x ^ 2 := (intervalIntegral.integral_const_mul q _).symm
    _ ≤ ∫ x in a..b, p x * D x ^ 2 :=
      intervalIntegral.integral_mono_on hab hSmall hBig (fun x hx =>
        mul_le_mul_of_nonneg_right (hLocal x hx) (sq_nonneg _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hGlobal
        (Filter.Eventually.of_forall fun x => mul_nonneg (hp x) (sq_nonneg _))

private theorem tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by norm_num))
    (Real.cosh_pos u).le

private theorem tanh_one_pos : 0 < Real.tanh (1 : ℝ) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have h : Real.exp (-(1 : ℝ)) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  exact div_pos (div_pos (sub_pos.mpr h) (by norm_num)) (Real.cosh_pos _)

/-- An explicit integrable upper bound for exp(y) sech²(y). -/
private theorem exp_mul_one_sub_tanh_sq_le (y : ℝ) :
    Real.exp y * (1 - Real.tanh y ^ 2) ≤ 4 * Real.exp (-y) := by
  have hc : 0 < Real.cosh y := Real.cosh_pos y
  have hcsq : 0 < Real.cosh y ^ (2 : ℕ) := pow_pos hc _
  have hSech : 1 - Real.tanh y ^ 2 = 1 / Real.cosh y ^ 2 := by
    apply (eq_div_iff hcsq.ne').2
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ hcsq.ne',
      Real.cosh_sq_sub_sinh_sq]
  have hExpLe : Real.exp y ≤ 2 * Real.cosh y := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-y)]
  have hExpSq : Real.exp y ^ (2 : ℕ) ≤ (2 * Real.cosh y) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos y).le hExpLe 2
  have hExpInv : Real.exp y ^ (2 : ℕ) * Real.exp (-y) = Real.exp y := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos y).ne'] <;> ring
  rw [hSech, mul_one_div]
  apply (div_le_iff₀ hcsq).2
  calc
    Real.exp y = Real.exp y ^ (2 : ℕ) * Real.exp (-y) := hExpInv.symm
    _ ≤ (2 * Real.cosh y) ^ (2 : ℕ) * Real.exp (-y) :=
      mul_le_mul_of_nonneg_right hExpSq (Real.exp_pos (-y)).le
    _ = _ := by ring

private theorem exp_abs_tail_integrable {G : ℝ} (hG : 0 < G) :
    Integrable (fun x : ℝ => Real.exp (-G * |x|)) := by
  have hLeft : IntegrableOn (fun x : ℝ => Real.exp (-G * |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hG 0).congr_fun (fun x hx => by
      have hX : x ≤ 0 := hx
      rw [abs_of_nonpos hX]
      congr 1 <;> ring) measurableSet_Iic
  have hRight : IntegrableOn (fun x : ℝ => Real.exp (-G * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hG) 0).congr_fun (fun x hx => by
      have hX : 0 < x := hx
      rw [abs_of_pos hX]) measurableSet_Ioi
  have ht := hLeft.union hRight
  rw [Iic_union_Ioi, integrableOn_univ] at ht
  exact ht

private theorem exp_abs_tail_integral {G : ℝ} (hG : 0 < G) :
    (∫ x : ℝ, Real.exp (-G * |x|)) = 2 / G := by
  rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-G * x)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hG) 0]
  simp only [mul_zero, Real.exp_zero, div_neg, neg_neg]
  ring

def gammaSquareConstant : ℝ := 8 / (Real.exp (-2) * Real.tanh 1 ^ 2)

/-- The original §3 upper endpoint order for G≥1, with an explicit absolute
constant. The time slice has τ=1-t and the original density p. -/
theorem gamma_square_contact_upper_large
    (t G : ℝ) (p m A : ℝ → ℝ) (ht : (1 : ℝ) / 2 ≤ t) (hG : 1 ≤ G)
    (hp : ∀ x, 0 ≤ p x) (hp₀ : 0 < p 0)
    (hm : ∀ x, |m x| ≤ 1) (hOdd : ∀ x, m (-x) = -m x) (hm₀ : m 0 = 0)
    (hA : Continuous A) (hDerivative : ∀ x, HasDerivAt m (A x) x)
    (hTanh : ∀ x, 0 ≤ x → Real.tanh (G * x) ≤ m x)
    (hRatioLo : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (hRatioHi : ∀ x, p x ≤ p 0 * Real.exp (G * |x|))
    (hContactInt : Integrable (fun x => (1 - m x ^ 2) * p x))
    (hEnergyInt : Integrable (fun x => p x * A x ^ 2))
    (hContact : (∫ x : ℝ, (1 - m x ^ 2) * p x) = 1 - t)
    (hEnergy : (∫ x : ℝ, p x * A x ^ 2) = 1) :
    G ^ 2 * (1 - t) ≤ gammaSquareConstant := by
  have hGpos : 0 < G := by linarith
  have hAbsBar (x : ℝ) : Real.tanh (G * |x|) ≤ |m x| := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      exact (hTanh x hx).trans (le_abs_self _)
    · rw [abs_of_neg (lt_of_not_ge hx)]
      have hb := hTanh (-x) (by linarith)
      rw [hOdd x] at hb
      exact hb.trans (neg_le_abs _)
  have hTail : 1 - t ≤ 8 * p 0 / G := by
    have hDom : Integrable (fun x : ℝ => (4 * p 0) * Real.exp (-G * |x|)) :=
      (exp_abs_tail_integrable hGpos).const_mul _
    have hPt (x : ℝ) : (1 - m x ^ 2) * p x ≤ (4 * p 0) * Real.exp (-G * |x|) := by
      let y : ℝ := G * |x|
      have hy : 0 ≤ y := mul_nonneg hGpos.le (abs_nonneg x)
      have hmSq : m x ^ 2 ≤ 1 := by
        rw [← sq_abs (m x)]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hm x) 2
      have hTanhSq : Real.tanh y ^ 2 ≤ m x ^ 2 := by
        rw [← sq_abs (m x)]
        exact pow_le_pow_left₀ (tanh_nonneg_of_nonneg hy) (hAbsBar x) 2
      calc
        _ ≤ (1 - m x ^ 2) * (p 0 * Real.exp y) :=
          mul_le_mul_of_nonneg_left (hRatioHi x) (sub_nonneg.mpr hmSq)
        _ = p 0 * (Real.exp y * (1 - m x ^ 2)) := by ring
        _ ≤ p 0 * (Real.exp y * (1 - Real.tanh y ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sub_le_sub_left hTanhSq _) (Real.exp_pos y).le) hp₀.le
        _ ≤ p 0 * (4 * Real.exp (-y)) :=
          mul_le_mul_of_nonneg_left (exp_mul_one_sub_tanh_sq_le y) hp₀.le
        _ = _ := by
          have hy' : -y = -G * |x| := by dsimp only [y]; ring
          rw [hy']
          ring
    calc
      1 - t = ∫ x : ℝ, (1 - m x ^ 2) * p x := hContact.symm
      _ ≤ ∫ x : ℝ, (4 * p 0) * Real.exp (-G * |x|) :=
        integral_mono hContactInt hDom hPt
      _ = _ := by
        rw [integral_const_mul, exp_abs_tail_integral hGpos]
        ring
  let ell : ℝ := 1 / G
  let q : ℝ := Real.exp (-2) * p 0
  have hEll : 0 < ell := div_pos zero_lt_one hGpos
  have hGell : G * ell = 1 := by dsimp only [ell]; field_simp [hGpos.ne']
  have hEllOne : ell ≤ 1 := by
    dsimp only [ell]
    exact (div_le_iff₀ hGpos).2 (by simpa only [one_mul] using hG)
  have hLocal (x : ℝ) (hx : x ∈ Icc 0 ell) : q ≤ p x := by
    have hx₀ : 0 ≤ x := hx.1
    have hx₁ : x ≤ 1 := hx.2.trans hEllOne
    have hq1 : x ^ 2 / (2 * t) ≤ 1 := by
      apply (div_le_iff₀ (show 0 < 2 * t by linarith)).2
      have hsq : x ^ 2 ≤ (1 : ℝ) := by
        simpa only [one_pow] using pow_le_pow_left₀ hx₀ hx₁ (2 : ℕ)
      linarith
    have hlin : G * x ≤ 1 := hGell ▸ mul_le_mul_of_nonneg_left hx.2 hGpos.le
    have hExp : -2 ≤ -x ^ 2 / (2 * t) - G * |x| := by
      rw [abs_of_nonneg hx₀]
      have hneg : -x ^ 2 / (2 * t) = -(x ^ 2 / (2 * t)) := by ring
      rw [hneg]
      linarith
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hExp) hp₀.le).trans (hRatioLo x)
  have hWeakC := interval_energy_ge_of_derivative_jump m A hEll hA hDerivative
  simp only [hm₀, sub_zero] at hWeakC
  have hTanhAt : Real.tanh 1 ≤ m ell := by
    simpa only [hGell] using hTanh ell hEll.le
  have hSquare : Real.tanh 1 ^ 2 ≤ ell * (∫ x in (0 : ℝ)..ell, A x ^ 2) :=
    (pow_le_pow_left₀ tanh_one_pos.le hTanhAt 2).trans hWeakC
  have hUnweighted : G * Real.tanh 1 ^ 2 ≤ ∫ x in (0 : ℝ)..ell, A x ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hSquare hGpos.le
    simpa only [← mul_assoc, hGell, one_mul] using hh
  have hWeighted := weighted_energy_ge_on_interval p A hEll.le hA hp hLocal hEnergyInt
  have hLower : q * (G * Real.tanh 1 ^ 2) ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_left hUnweighted (show 0 ≤ q by dsimp only [q]; positivity)).trans hWeighted
    rwa [hEnergy] at hh
  let K : ℝ := Real.exp (-2) * Real.tanh 1 ^ 2
  have hK : 0 < K := mul_pos (Real.exp_pos _) (pow_pos tanh_one_pos 2)
  have hTimes : (1 - t) * G ≤ 8 * p 0 := (le_div_iff₀ hGpos).1 hTail
  have hFinal : K * (G ^ 2 * (1 - t)) ≤ 8 := by
    calc
      _ = K * G * ((1 - t) * G) := by ring
      _ ≤ K * G * (8 * p 0) := mul_le_mul_of_nonneg_left hTimes (mul_nonneg hK.le hGpos.le)
      _ = 8 * (q * (G * Real.tanh 1 ^ 2)) := by dsimp only [q, K]; ring
      _ ≤ 8 := by linarith [hLower]
  change G ^ 2 * (1 - t) ≤ 8 / K
  apply (le_div_iff₀ hK).2
  rwa [mul_comm K (G ^ 2 * (1 - t))] at hFinal

end SKPankovContact

#print axioms SKPankovContact.interval_energy_ge_of_derivative_jump
#print axioms SKPankovContact.gamma_square_contact_upper_large
