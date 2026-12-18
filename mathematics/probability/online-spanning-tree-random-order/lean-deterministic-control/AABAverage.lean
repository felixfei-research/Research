import AABUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Set Finset MeasureTheory
open scoped Interval
noncomputable section
namespace OnlineTreeControl

def isControl {K : ℕ} (M : ℝ) (u : ℝ → Rates K) : Prop :=
  Measurable u ∧ ∀ t, u t ∈ Icc 0 (fun _ => M)

def average {K : ℕ} (u : ℝ → Rates K) (a b : ℝ) (i : Fin K × Fin K ⊕ Fin K) : ℝ :=
  (∫ t in a..b, u t i)/(b-a)

theorem bounded_interval_integrable {f : ℝ → ℝ} (hf : Measurable f) {M a b : ℝ}
    (h : ∀ t, f t ∈ Icc 0 M) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound (by simp [uIoc, Real.volume_Ioc]) hf.aestronglyMeasurable M
  exact ae_of_all _ fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (h t).1] using (h t).2

theorem average_admissible {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K} (hu : isControl M u)
    (hab : a < b) : average u a b ∈ Icc 0 (fun _ => M) := by
  have hdt := sub_pos.mpr hab
  constructor
  · intro i
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall hab.le (fun t => (hu.2 t).1 i)) hdt.le
  · intro i
    apply (div_le_iff₀ hdt).2
    have hi : IntervalIntegrable (fun t => u t i) volume a b :=
      bounded_interval_integrable ((measurable_pi_apply i).comp hu.1) (fun t => ⟨(hu.2 t).1 i,(hu.2 t).2 i⟩)
    have h := intervalIntegral.integral_mono_on hab.le hi intervalIntegrable_const
      (fun t _ => (hu.2 t).2 i)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

theorem average_square_le (f : ℝ → ℝ) (hf : Measurable f) (M a b : ℝ)
    (h : ∀ t, f t ∈ Icc 0 M) (hab : a < b) :
    (b-a)*((∫ t in a..b, f t)/(b-a))^2 ≤ ∫ t in a..b, (f t)^2 := by
  let c := (∫ t in a..b, f t)/(b-a)
  have hd := sub_pos.mpr hab
  have hfi := bounded_interval_integrable (a:=a) (b:=b) hf h
  have hsq : IntervalIntegrable (fun t => (f t)^2) volume a b :=
    bounded_interval_integrable (hf.pow_const 2)
      (fun t => ⟨sq_nonneg _, pow_le_pow_left₀ (h t).1 (h t).2 _⟩)
  have hl := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le
    (fun t => sq_nonneg (f t-c))
  have he : (fun t => (f t-c)^2) = fun t => (f t)^2 - (2*c)*f t + c^2 := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add (hsq.sub (hfi.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq (hfi.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hl
  have hc : (b-a)*c = ∫ t in a..b, f t := by
    dsimp [c]
    field_simp
  change (b-a)*c^2 ≤ _
  rw [← hc] at hl
  linarith [show (2*c)*((b-a)*c) = 2*((b-a)*c^2) by ring]

#print axioms average_admissible
#print axioms average_square_le
end OnlineTreeControl
