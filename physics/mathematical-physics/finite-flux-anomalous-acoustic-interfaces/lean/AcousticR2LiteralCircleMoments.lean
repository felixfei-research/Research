import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

noncomputable section
open MeasureTheory
open scoped Interval

namespace AcousticR2

/-- Original signed torus normalized measure dk/(2 pi), without any rescaling of frequency. -/
def circleMean (f : ℝ → ℝ) : ℝ :=
  (∫ k in -Real.pi..Real.pi, f k) / (2*Real.pi)

theorem circleMean_const (c : ℝ) : circleMean (fun _ => c) = c := by
  unfold circleMean
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero] <;> ring

theorem circleMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    circleMean (fun k => f k+g k) = circleMean f+circleMean g := by
  unfold circleMean
  rw [intervalIntegral.integral_add (μ := volume)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem circleMean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    circleMean (fun k => f k-g k) = circleMean f-circleMean g := by
  unfold circleMean
  rw [intervalIntegral.integral_sub (μ := volume)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem circleMean_scale (c : ℝ) (f : ℝ → ℝ) :
    circleMean (fun k => c*f k) = c*circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_const_mul]
  ring

theorem circleMean_eq_primitive {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ k, HasDerivAt F (f k) k) :
    circleMean f = (F Real.pi-F (-Real.pi))/(2*Real.pi) := by
  unfold circleMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ => hF k) (hf.intervalIntegrable _ _)]

/-- The actual z in the paper, cos²(k/2), written in its affine cosine form. -/
def z (k : ℝ) : ℝ := (1+Real.cos k)/2

theorem z_eq_cos_sq (k : ℝ) : z k = Real.cos (k/2)^2 := by
  have h : 2*(k/2)=k := by ring
  have h2 := Real.cos_two_mul (k/2)
  rw [h] at h2
  unfold z
  linarith only [h2]

theorem continuous_z : Continuous z := by unfold z; fun_prop

theorem z_bounds (k : ℝ) : 0 ≤ z k ∧ z k ≤ 1 := by
  unfold z
  constructor <;> linarith only [Real.neg_one_le_cos k, Real.cos_le_one k]

theorem circleMean_z : circleMean z = 1/2 := by
  let F : ℝ → ℝ := fun k => (1/2)*k+(1/2)*Real.sin k
  have hh (k : ℝ) : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
  have hF (k : ℝ) : HasDerivAt F (z k) k := by
    have h := ((hh k).const_mul (1/2)).add ((Real.hasDerivAt_sin k).const_mul (1/2))
    convert h using 1 <;> unfold z <;> ring
  rw [circleMean_eq_primitive continuous_z hF]
  simp only [F, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, add_zero]
  field_simp [Real.pi_ne_zero] <;> ring

theorem circleMean_z_sq : circleMean (fun k => z k^2) = 3/8 := by
  let F : ℝ → ℝ := fun k => (3/8)*k + (1/2)*Real.sin k + (1/16)*Real.sin (2*k)
  have hF (k : ℝ) : HasDerivAt F (z k^2) k := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
    have hv : HasDerivAt (fun x : ℝ => 2*x) 2 k := by
      simpa only [mul_one] using hi.const_mul (2 : ℝ)
    have hs₂ := (Real.hasDerivAt_sin (2*k)).comp k hv
    have h := ((hi.const_mul (3/8)).add ((Real.hasDerivAt_sin k).const_mul (1/2))).add
      (hs₂.const_mul (1/16))
    convert h using 1 <;> dsimp only [Function.comp_def] <;> unfold z <;>
      rw [Real.cos_two_mul] <;> ring
  rw [circleMean_eq_primitive (continuous_z.pow 2) hF]
  have hpos : Real.sin (2*Real.pi) = 0 := by rw [Real.sin_two_mul, Real.sin_pi, mul_zero, zero_mul]
  have hneg : Real.sin (2*(-Real.pi)) = 0 := by rw [mul_neg, Real.sin_neg, hpos, neg_zero]
  simp only [F, Real.sin_neg Real.pi, Real.sin_pi, neg_zero, hpos, hneg, mul_zero, add_zero]
  field_simp [Real.pi_ne_zero] <;> ring

private def root3 : ℝ := Real.sqrt 3
private def r : ℝ := 2-root3
private def den (k : ℝ) : ℝ := 1+r*Real.cos k
private def num (k : ℝ) : ℝ := r*Real.sin k
private def v (k : ℝ) : ℝ := num k/den k
private def squareTotal (k : ℝ) : ℝ := den k^2 + num k^2

private theorem root3_sq : root3^2 = 3 := Real.sq_sqrt (by norm_num)
private theorem root3_pos : 0 < root3 := Real.sqrt_pos.mpr (by norm_num)
private theorem r_bounds : 0 < r ∧ r < 1 := by
  unfold r
  constructor <;> nlinarith only [root3_sq, root3_pos]

private theorem r_square_id : 1+r^2 = 4*r := by
  unfold r
  nlinarith only [root3_sq]

private theorem r_other_id : 1-r^2 = 2*root3*r := by
  unfold r
  nlinarith only [root3_sq]

private theorem den_pos (k : ℝ) : 0 < den k := by
  have h := mul_nonneg r_bounds.1.le (show 0 ≤ Real.cos k+1 by linarith only [Real.neg_one_le_cos k])
  unfold den
  nlinarith only [h, r_bounds.2]

private theorem squareTotal_pos (k : ℝ) : 0 < squareTotal k :=
  add_pos_of_pos_of_nonneg (pow_pos (den_pos k) 2) (sq_nonneg _)

private theorem squareTotal_cos (k : ℝ) : squareTotal k = 1+2*r*Real.cos k+r^2 := by
  have hh := congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq k)
  unfold squareTotal num den
  nlinarith only [hh]

private theorem squareTotal_rate (k : ℝ) : squareTotal k = 2*r*(2+Real.cos k) := by
  rw [squareTotal_cos]
  nlinarith only [r_square_id]

private theorem two_add_cos_pos (k : ℝ) : 0 < 2+Real.cos k := by
  linarith only [Real.neg_one_le_cos k]

private theorem deriv_angle (k : ℝ) :
    HasDerivAt (fun x => Real.arctan (v x)) ((r*Real.cos k+r^2)/squareTotal k) k := by
  have hnum : HasDerivAt num (r*Real.cos k) k := (Real.hasDerivAt_sin k).const_mul r
  have hden : HasDerivAt den (r*(-Real.sin k)) k :=
    ((Real.hasDerivAt_cos k).const_mul r).const_add 1
  have hv : HasDerivAt v
      ((r*Real.cos k*den k-num k*(r*(-Real.sin k)))/den k^2) k :=
    hnum.div hden (den_pos k).ne'
  have h := (Real.hasDerivAt_arctan (v k)).comp k hv
  have hn : r*Real.cos k*den k-num k*(r*(-Real.sin k)) = r*Real.cos k+r^2 := by
    have hh := congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq k)
    unfold den num
    nlinarith only [hh]
  have hq : 1+v k^2 = squareTotal k / den k^2 := by
    unfold v squareTotal
    field_simp [(den_pos k).ne'] <;> ring
  have hd :
      (1 / (1+v k^2))*((r*Real.cos k*den k-num k*(r*(-Real.sin k)))/den k^2) =
        (r*Real.cos k+r^2)/squareTotal k := by
    rw [hq, hn]
    field_simp [(den_pos k).ne', (squareTotal_pos k).ne'] <;> ring
  rw [← hd]
  exact h

private def poissonPrimitive (k : ℝ) : ℝ := (1/root3)*(k-2*Real.arctan (v k))

private theorem deriv_poissonPrimitive (k : ℝ) :
    HasDerivAt poissonPrimitive (1/(2+Real.cos k)) k := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id k
  have h := (hi.sub ((deriv_angle k).const_mul 2)).const_mul (1/root3)
  have he : (1/root3)*(1-2*((r*Real.cos k+r^2)/squareTotal k)) =
      1/(2+Real.cos k) := calc
    _ = (1/root3)*((1-r^2)/squareTotal k) := by
      field_simp [root3_pos.ne', (squareTotal_pos k).ne'] <;>
        rw [squareTotal_cos] <;> ring
    _ = (1/root3)*((2*root3*r)/(2*r*(2+Real.cos k))) := by
      rw [r_other_id, squareTotal_rate]
    _ = _ := by
      field_simp [root3_pos.ne', r_bounds.1.ne', (two_add_cos_pos k).ne'] <;> ring
  rw [← he]
  exact h

/-- The literal reciprocal moment, proved by a bounded arctangent primitive on the full
signed interval. This avoids any unverified improper change of variables at ±π. -/
theorem circleMean_inv_two_add_cos :
    circleMean (fun k => 1/(2+Real.cos k)) = 1/Real.sqrt 3 := by
  have hc : Continuous (fun k : ℝ => 1/(2+Real.cos k)) :=
    continuous_const.div (continuous_const.add Real.continuous_cos) (fun k => (two_add_cos_pos k).ne')
  rw [circleMean_eq_primitive hc deriv_poissonPrimitive]
  change (poissonPrimitive Real.pi-poissonPrimitive (-Real.pi))/(2*Real.pi) = 1/root3
  simp only [poissonPrimitive, v, num, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero,
    zero_div, Real.arctan_zero, sub_zero]
  field_simp [Real.pi_ne_zero, root3_pos.ne'] <;> ring

theorem circleMean_inv_one_add_two_z :
    circleMean (fun k => 1/(1+2*z k)) = 1/Real.sqrt 3 := by
  have h : (fun k => 1/(1+2*z k)) = (fun k => 1/(2+Real.cos k)) := by
    funext k
    congr 1
    unfold z
    ring
  rw [h, circleMean_inv_two_add_cos]

end AcousticR2
