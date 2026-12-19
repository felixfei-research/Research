import XuKineticInnovation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem innovationKernel_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ innovationKernel u := by
  unfold innovationKernel
  apply sub_nonneg.mpr
  exact Real.exp_le_exp.mpr (by linarith)

theorem innovationKernel_le_exp (u : ℝ) : innovationKernel u ≤ Real.exp (-u/2) := by
  unfold innovationKernel
  linarith [Real.exp_pos (-(3*u)/2)]

noncomputable def sampledCovariance (s t : ℝ) : ℝ :=
  ∫ u in 0..min s t, innovationKernel (s-u)*innovationKernel (t-u)

theorem sampledCovariance_symm (s t : ℝ) :
    sampledCovariance s t = sampledCovariance t s := by
  unfold sampledCovariance
  simp only [min_comm t s, mul_comm (innovationKernel (t - _))]

theorem sampledCovariance_interval {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ sampledCovariance s t ∧
    sampledCovariance s t ≤ Real.exp (-(t-s)/2) := by
  unfold sampledCovariance
  rw [min_eq_left hst]
  have hK : Continuous innovationKernel := by unfold innovationKernel; fun_prop
  have hc : Continuous (fun u : ℝ => innovationKernel (s-u)*innovationKernel (t-u)) := by fun_prop
  have hG : Continuous (fun u : ℝ => Real.exp (-(t-s)/2)*Real.exp (u-s)) := by fun_prop
  refine ⟨intervalIntegral.integral_nonneg hs (fun u hu => mul_nonneg
    (innovationKernel_nonneg (sub_nonneg.mpr hu.2))
    (innovationKernel_nonneg (sub_nonneg.mpr (hu.2.trans hst)))), ?_⟩
  have hbound (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) :
      innovationKernel (s-u)*innovationKernel (t-u) ≤ Real.exp (-(t-s)/2)*Real.exp (u-s) := by
    rw [← Real.exp_add]
    have e : -(t-s)/2+(u-s) = -(s-u)/2 + -(t-u)/2 := by ring
    rw [e, Real.exp_add]
    exact mul_le_mul (innovationKernel_le_exp _) (innovationKernel_le_exp _)
      (innovationKernel_nonneg (sub_nonneg.mpr (hu.2.trans hst))) (Real.exp_nonneg _)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hs
    (hc.intervalIntegrable 0 s) (hG.intervalIntegrable 0 s) hbound
  apply hmono.trans
  rw [intervalIntegral.integral_const_mul]
  have hI : (∫ u in (0:ℝ)..s, Real.exp (u-s)) = 1-Real.exp (-s) := by
    have hD (u : ℝ) : HasDerivAt (fun x => Real.exp (x-s)) (Real.exp (u-s)) u := by
      simpa using ((hasDerivAt_id u).sub_const s).exp
    have hcon : Continuous (fun u : ℝ => Real.exp (u-s)) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hD u) (hcon.intervalIntegrable 0 s)
    simpa using h
  rw [hI]
  nlinarith [mul_nonneg (Real.exp_nonneg (-(t-s)/2)) (Real.exp_nonneg (-s))]

theorem sampledCovariance_abs_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |sampledCovariance s t| ≤ Real.exp (-|t-s|/2) := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sampledCovariance_interval hs h).1]
    exact (sampledCovariance_interval hs h).2
  · rw [sampledCovariance_symm s t, abs_of_nonneg (sampledCovariance_interval ht h).1,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (sampledCovariance_interval ht h).2

end XuLargeN
