import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory
namespace OverhauserActual

def waveNumber (U : ℝ) := Real.pi/(2*U)
def tangentSine (U x : ℝ) := Real.sin (waveNumber U*x)
def green (U : ℝ) (u : ℝ→ℝ) (x : ℝ) := ∫ y in 0..U, min x y *u y
def normSq (U : ℝ) (u : ℝ→ℝ) := ∫ x in 0..U, (u x)^2
def quadratic (U : ℝ) (u : ℝ→ℝ) := ∫ x in 0..U, u x * green U u x

lemma kpos {U : ℝ} (hU : 0<U) : 0<waveNumber U := by unfold waveNumber; positivity

lemma k_end {U : ℝ} (hU : 0<U) : waveNumber U*U=Real.pi/2 := by
  unfold waveNumber
  field_simp

lemma derivative_y_sin {k y : ℝ} (hk : k≠0) :
    HasDerivAt (fun z => -z*Real.cos (k*z)/k + Real.sin (k*z)/k^2)
      (y*Real.sin (k*y)) y := by
  have hs := (Real.hasDerivAt_sin (k*y)).comp y ((hasDerivAt_id y).const_mul k)
  have hc := (Real.hasDerivAt_cos (k*y)).comp y ((hasDerivAt_id y).const_mul k)
  have hh := (((hasDerivAt_id y).neg.mul hc).div_const k).add (hs.div_const (k^2))
  convert hh using 1
  simp only [Function.comp_apply, Pi.neg_apply, id_eq]
  field_simp
  ring

lemma derivative_sin {k y : ℝ} (hk : k≠0) :
    HasDerivAt (fun z => -Real.cos (k*z)/k) (Real.sin (k*y)) y := by
  have hc := (Real.hasDerivAt_cos (k*y)).comp y ((hasDerivAt_id y).const_mul k)
  convert (hc.neg.div_const k) using 1
  simp [hk]

theorem tangent_green_eigenfunction {U x : ℝ} (hU : 0<U) (hx : x∈Icc 0 U) :
    green U (tangentSine U) x = tangentSine U x / (waveNumber U)^2 := by
  let k := waveNumber U
  have hk : k≠0 := (kpos hU).ne'
  have hs : Continuous (tangentSine U) := by unfold tangentSine; fun_prop
  have hcont : Continuous (fun y => min x y * tangentSine U y) :=
    (continuous_const.min continuous_id).mul hs
  unfold green
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x U)]
  have hleft : (∫ y in (0:ℝ)..x, min x y*tangentSine U y) =
      ∫ y in (0:ℝ)..x, y*Real.sin (k*y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp [min_eq_right hy.2,tangentSine,k]
  have hright : (∫ y in x..U, min x y*tangentSine U y) =
      x * ∫ y in x..U, Real.sin (k*y) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.2] at hy
    simp [min_eq_left hy.1,tangentSine,k]
  rw [hleft,hright,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => derivative_y_sin hk) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => derivative_sin hk) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hKU : k*U=Real.pi/2 := k_end hU
  rw [hKU, Real.cos_pi_div_two]
  simp only [zero_mul,zero_div,neg_zero,zero_add,sub_zero,zero_sub]
  change _ = Real.sin (k*x)/k^2
  ring_nf
  simp

theorem tangent_quadratic_exact {U : ℝ} (hU : 0<U) :
    quadratic U (tangentSine U) = normSq U (tangentSine U)/(waveNumber U)^2 := by
  unfold quadratic normSq
  rw [div_eq_mul_inv,mul_comm _ ((waveNumber U)^2)⁻¹, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hU.le] at hx
  change tangentSine U x*green U (tangentSine U) x = _
  rw [tangent_green_eigenfunction hU hx]
  ring

end OverhauserActual

namespace OverhauserActual
lemma sine_sq_deriv {k x : ℝ} (hk : k≠0) :
    HasDerivAt (fun z => z/2 - Real.sin (2*k*z)/(4*k)) ((Real.sin (k*x))^2) x := by
  have hh := ((Real.hasDerivAt_sin (2*k*x)).comp x ((hasDerivAt_id x).const_mul (2*k))).div_const (4*k)
  convert ((hasDerivAt_id x).div_const 2).sub hh using 1
  try simp only [Function.comp_apply,id_eq]
  rw [show (2:ℝ)*k*x=2*(k*x) by ring,Real.cos_two_mul]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (k*x)]

theorem sine_mass {U : ℝ} (hU : 0<U) : normSq U (tangentSine U) = U/2 := by
  unfold normSq tangentSine
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => sine_sq_deriv (kpos hU).ne') (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show 2*waveNumber U*U = Real.pi by rw [mul_assoc,k_end hU]; ring, Real.sin_pi]
  simp

theorem exact_tangent_sine_gain {U : ℝ} (hU : 0<U) (hp : Real.pi^3<4*U^2) :
    Real.pi*normSq U (tangentSine U) < quadratic U (tangentSine U) := by
  rw [tangent_quadratic_exact hU, sine_mass hU]
  have hK : 0 < waveNumber U^2 := pow_pos (kpos hU) _
  apply (lt_div_iff₀ hK).2
  have hx : Real.pi*waveNumber U^2<1 := by
    unfold waveNumber
    rw [div_pow,←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hp]
  have hh := mul_lt_mul_of_pos_right hx (show 0<U/2 by positivity)
  nlinarith only [hh]
end OverhauserActual
