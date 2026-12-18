import SylvesterSliceArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set MeasureTheory intervalIntegral
noncomputable section
namespace SylvesterTriangle

theorem betaReal_nat (a b : ℕ) :
    (∫ t : ℝ in 0..1, t^a*(1-t)^b) =
      (a.factorial : ℝ)*(b.factorial : ℝ)/((a+b+1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,Nat.add_zero]
    rw [integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
    field_simp
  | succ b ih =>
    let U (x : ℝ) := (1-x)^(b+1)
    let V (x : ℝ) := x^(a+1)/(a+1)
    have hU (x : ℝ) : HasDerivAt U (-(b+1 : ℝ)*(1-x)^b) x := by
      have h := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (b+1)
      convert h using 1
      simp [Nat.cast_add]
      ring
    have hV (x : ℝ) : HasDerivAt V (x^a) x := by
      have h := ((hasDerivAt_id x).pow (a+1)).div_const (a+1:ℝ)
      convert h using 1
      simp [Nat.cast_add]
      field_simp
    have cU : Continuous fun x : ℝ => -(b+1 : ℝ)*(1-x)^b := by fun_prop
    have cV : Continuous fun x : ℝ => x^a := by fun_prop
    have cu : Continuous U := by dsimp [U]; fun_prop
    have cv : Continuous V := by dsimp [V]; fun_prop
    have IBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      cu.continuousOn cv.continuousOn (fun x _ => hU x) (fun x _ => hV x)
      (cU.intervalIntegrable 0 1) (cV.intervalIntegrable 0 1)
    have hE : (∫ t : ℝ in 0..1, t^a*(1-t)^(b+1)) =
      ((b+1:ℝ)/(a+1:ℝ))*(∫ t : ℝ in 0..1, t^(a+1)*(1-t)^b) := by
      have hleft : (fun x : ℝ => U x*x^a) = fun x => x^a*(1-x)^(b+1) := by
        ext x; simp [U,mul_comm]
      have hright : (fun x : ℝ => (-(b+1 : ℝ)*(1-x)^b)*V x) =
          fun x => -((b+1:ℝ)/(a+1:ℝ))*(x^(a+1)*(1-x)^b) := by ext x; dsimp [V]; ring
      rw [hleft,hright,intervalIntegral.integral_const_mul] at IBP
      simp [U,V,zero_pow (Nat.succ_ne_zero _)] at IBP
      linarith
    rw [hE,ih]
    have e : a+(b+1)+1=a+1+b+1 := by omega
    rw [e,Nat.factorial_succ a,Nat.factorial_succ b]
    push_cast
    field_simp

theorem weighted_cap_baseline (K : NormalBody) (m : ℕ) :
    (∫ z in 0..K.height,
      K.extendedWidth z *
        (Real.sqrt (capArea K.extendedWidth K.height z)*
          (1-Real.sqrt (capArea K.extendedWidth K.height z)))^m) =
        2 * ((m+1).factorial : ℝ)*(m.factorial : ℝ)/((2*m+2).factorial : ℝ) := by
  let W := K.extendedWidth
  let A := capArea W K.height
  let g (r : ℝ) := 2*r^(m+1)*(1-r)^m
  let F (r : ℝ) := ∫ t in 0..r, g t
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have hA : Continuous A :=
    (show Differentiable ℝ A from fun x => (tail_derivative K.extendedWidth_continuous _ x).differentiableAt).continuous
  have hFs (r : ℝ) : HasDerivAt F (g r) r :=
    integral_hasDerivAt_right (hcg.intervalIntegrable _ _)
      hcg.aestronglyMeasurable.stronglyMeasurableAtFilter hcg.continuousAt
  let Q (z : ℝ) := - F (Real.sqrt (A z))
  have hQ : Continuous Q :=
    ((show Differentiable ℝ F from fun x => (hFs x).differentiableAt).continuous.comp
      (Real.continuous_sqrt.comp hA)).neg
  let u (z : ℝ) := W z * (Real.sqrt (A z)*(1-Real.sqrt (A z)))^m
  have huf : Continuous u := by
    dsimp [u]
    exact K.extendedWidth_continuous.mul (((Real.continuous_sqrt.comp hA).mul
      (continuous_const.sub (Real.continuous_sqrt.comp hA))).pow m)
  have hD (z : ℝ) (hz : z ∈ Ioo 0 K.height) : HasDerivAt Q (u z) z := by
    have hp := K.cap_positive ⟨hz.1.le,hz.2⟩
    have hS := (tail_derivative K.extendedWidth_continuous K.height z).sqrt hp.ne'
    convert ((hFs (Real.sqrt (A z))).comp z hS).neg using 1
    have hs : Real.sqrt (A z) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    change u z = -(g (Real.sqrt (A z)) * (-W z / (2*Real.sqrt (A z))))
    dsimp only [u,g]
    rw [pow_succ,mul_pow]
    field_simp [hs]
    <;> ring
  change (∫ z in 0..K.height, u z) = _
  rw [integral_eq_sub_of_hasDerivAt_of_le K.height_pos.le hQ.continuousOn hD
    (huf.intervalIntegrable _ _)]
  have hZero : A K.height = 0 := integral_same
  have hOne : A 0 = 1 := K.total_width_integral
  change -F (Real.sqrt (A K.height)) - (-F (Real.sqrt (A 0))) = _
  rw [hZero,hOne,Real.sqrt_zero,Real.sqrt_one]
  simp only [F,integral_same,neg_zero,zero_sub,neg_neg]
  change (∫ t : ℝ in 0..1, 2*t^(m+1)*(1-t)^m) = _
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,betaReal_nat]
  have e : m+1+m+1=2*m+2 := by omega
  rw [e]
  ring
end SylvesterTriangle
