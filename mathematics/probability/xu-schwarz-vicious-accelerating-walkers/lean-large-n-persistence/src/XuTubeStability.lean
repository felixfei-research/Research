import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem tube_stability_at {a e t : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (ht : t ∈ Icc (0 : ℝ) 1) {b : ℝ → ℝ} (hb : Continuous b)
    (hbe : ∀ s ∈ Icc (0 : ℝ) t, |b s| ≤ e) :
    |b t - a * (∫ s in 0..t, Real.exp (-a*(t-s)) * b s)| ≤ (1+a)*e := by
  have hcont : Continuous (fun s : ℝ => Real.exp (-a*(t-s)) * b s) := by
    fun_prop
  have habs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      |Real.exp (-a*(t-s))*b s| ≤ e := by
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hk : Real.exp (-a*(t-s)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans (hbe s hs)
  have hcomp : (∫ s in 0..t, |Real.exp (-a*(t-s))*b s|) ≤ ∫ _s in 0..t, e :=
    intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hcont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) habs
  have hnorm : |∫ s in 0..t, Real.exp (-a*(t-s))*b s| ≤ t*e := by
    have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
      (f := fun s : ℝ => Real.exp (-a*(t-s))*b s)
    simp only [Real.norm_eq_abs] at h
    apply h.trans
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hcomp
  calc
    _ ≤ |b t| + |a * (∫ s in 0..t, Real.exp (-a*(t-s))*b s)| := abs_sub _ _
    _ = |b t| + a * |∫ s in 0..t, Real.exp (-a*(t-s))*b s| := by
      rw [abs_mul,abs_of_nonneg ha]
    _ ≤ e + a*(t*e) := add_le_add (hbe t ⟨ht.1, le_rfl⟩) (mul_le_mul_of_nonneg_left hnorm ha)
    _ ≤ (1+a)*e := by
      have hte : t*e ≤ e := mul_le_of_le_one_left he ht.2
      nlinarith [mul_le_mul_of_nonneg_left hte ha]


noncomputable def tubeVelocityError (δ : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  b t - δ/2 * (∫ s in 0..t, Real.exp (-(δ/2)*(t-s))*b s)

noncomputable def tubePositionError (δ : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  ∫ s in 0..t, Real.exp (-(3*δ/2)*(t-s))*tubeVelocityError δ b s

theorem tubeVelocityError_continuous {δ : ℝ} {b : ℝ → ℝ} (hb : Continuous b) :
    Continuous (tubeVelocityError δ b) := by
  have he (t s : ℝ) : Real.exp (-(δ/2)*(t-s))*b s =
      Real.exp (-(δ/2)*t)*(Real.exp ((δ/2)*s)*b s) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have heq : tubeVelocityError δ b = fun t =>
      b t - δ/2 * (Real.exp (-(δ/2)*t) * (∫ s in 0..t, Real.exp ((δ/2)*s)*b s)) := by
    funext t
    unfold tubeVelocityError
    simp_rw [he, intervalIntegral.integral_const_mul]
  rw [heq]
  have hc : Continuous (fun s : ℝ => Real.exp ((δ/2)*s)*b s) := by fun_prop
  have hi := intervalIntegral.continuous_primitive (μ := volume) hc.intervalIntegrable (a := (0 : ℝ))
  fun_prop

theorem actual_tube_errors (δ : ℝ) (hd : δ ∈ Icc (0 : ℝ) 1) (e : ℝ) (he : 0 ≤ e)
    (b : ℝ → ℝ) (hb : Continuous b) (hbe : ∀ s ∈ Icc (0 : ℝ) 1, |b s| ≤ e)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |tubeVelocityError δ b t| ≤ 2*e ∧ |tubePositionError δ b t| ≤ 2*e := by
  have hv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |tubeVelocityError δ b s| ≤ 2*e := by
    apply (tube_stability_at (a := δ/2) (by linarith [hd.1]) he hs hb
      (fun x hx => hbe x ⟨hx.1, hx.2.trans hs.2⟩)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [hd.2]) he
  refine ⟨hv t ht, ?_⟩
  unfold tubePositionError
  have hh := tubeVelocityError_continuous (δ := δ) hb
  have hcont : Continuous (fun s : ℝ => Real.exp (-(3*δ/2)*(t-s)) * tubeVelocityError δ b s) :=
    (by fun_prop)
  have hav (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      |Real.exp (-(3*δ/2)*(t-s))*tubeVelocityError δ b s| ≤ 2*e := by
    rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    have le1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hd.1] : -(3*δ/2) ≤ 0)
        (sub_nonneg.mpr hs.2))
    exact (mul_le_of_le_one_left (abs_nonneg _) le1).trans (hv s ⟨hs.1, hs.2.trans ht.2⟩)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hcont.abs.intervalIntegrable 0 t) ((continuous_const : Continuous fun _ : ℝ => 2*e).intervalIntegrable 0 t) hav
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
    (f := fun s : ℝ => Real.exp (-(3*δ/2)*(t-s))*tubeVelocityError δ b s)
  simp only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono h
  exact (h.trans hmono).trans (mul_le_of_le_one_left (by positivity) ht.2)

end XuLargeN
