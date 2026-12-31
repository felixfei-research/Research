import EndoActualIntervalTrace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Real Set MeasureTheory
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoFrequency (a : ℝ) (n : ℤ) : ℝ := (n:ℝ)*Real.pi/a

theorem endo_integral_cos_frequency {a : ℝ} (ha : 0<a) (n : ℤ) :
    (∫ x in (0:ℝ)..a, Real.cos (endoFrequency a n*x)) = if n=0 then a else 0 := by
  by_cases hn : n=0
  · subst n
    simp [endoFrequency]
  · have hk : endoFrequency a n ≠ 0 := by
      unfold endoFrequency
      exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) ha.ne'
    have H : ∀ x∈uIcc (0:ℝ) a, HasDerivAt (fun x => Real.sin (endoFrequency a n*x)/endoFrequency a n)
        (Real.cos (endoFrequency a n*x)) x := by
      intro x _
      convert ((Real.hasDerivAt_sin (endoFrequency a n*x)).comp x ((hasDerivAt_id x).const_mul (endoFrequency a n))).div_const
        (endoFrequency a n) using 1
      simp [hk]
    have C : Continuous (fun x => Real.cos (endoFrequency a n*x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H (C.intervalIntegrable _ _), if_neg hn]
    have hEnd : endoFrequency a n*a = (n:ℝ)*Real.pi := by unfold endoFrequency;field_simp
    simp [hEnd, Real.sin_int_mul_pi]

theorem endo_cos_mul_integral {a : ℝ} (ha : 0<a) (m n : ℤ) :
    (∫ x in (0:ℝ)..a, Real.cos (endoFrequency a m*x)*Real.cos (endoFrequency a n*x)) =
      ((if m+n=0 then a else 0)+(if m-n=0 then a else 0))/2 := by
  have H : ∀ x : ℝ, Real.cos (endoFrequency a m*x)*Real.cos (endoFrequency a n*x) =
      (Real.cos (endoFrequency a (m+n)*x)+Real.cos (endoFrequency a (m-n)*x))/2 := by
    intro x
    rw [show endoFrequency a (m+n)*x = endoFrequency a m*x+endoFrequency a n*x by
      simp only [endoFrequency,Int.cast_add];ring,
      show endoFrequency a (m-n)*x = endoFrequency a m*x-endoFrequency a n*x by
      simp only [endoFrequency,Int.cast_sub];ring,
      Real.cos_add,Real.cos_sub]
    ring
  simp_rw [H]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((show Continuous (fun x => Real.cos (endoFrequency a (m+n)*x)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => Real.cos (endoFrequency a (m-n)*x)) by fun_prop).intervalIntegrable _ _),
    endo_integral_cos_frequency ha, endo_integral_cos_frequency ha]

theorem endo_sin_mul_integral {a : ℝ} (ha : 0<a) (m n : ℤ) :
    (∫ x in (0:ℝ)..a, Real.sin (endoFrequency a m*x)*Real.sin (endoFrequency a n*x)) =
      ((if m-n=0 then a else 0)-(if m+n=0 then a else 0))/2 := by
  have H : ∀ x : ℝ, Real.sin (endoFrequency a m*x)*Real.sin (endoFrequency a n*x) =
      (Real.cos (endoFrequency a (m-n)*x)-Real.cos (endoFrequency a (m+n)*x))/2 := by
    intro x
    rw [show endoFrequency a (m+n)*x = endoFrequency a m*x+endoFrequency a n*x by
      simp only [endoFrequency,Int.cast_add];ring,
      show endoFrequency a (m-n)*x = endoFrequency a m*x-endoFrequency a n*x by
      simp only [endoFrequency,Int.cast_sub];ring,
      Real.cos_add,Real.cos_sub]
    ring
  simp_rw [H]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((show Continuous (fun x => Real.cos (endoFrequency a (m-n)*x)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun x => Real.cos (endoFrequency a (m+n)*x)) by fun_prop).intervalIntegrable _ _),
    endo_integral_cos_frequency ha, endo_integral_cos_frequency ha]
#print axioms endo_integral_cos_frequency
#print axioms endo_cos_mul_integral
#print axioms endo_sin_mul_integral
end EndoConnected
