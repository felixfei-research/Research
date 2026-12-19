/- Generalization of published finite-feedback module MZFeedbackAverageL2Draft.lean; see source receipts. -/
import MZUnrestrictedAverageLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Convex

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZFeedbackUnrestricted

theorem locInt_interval {A : Type*} [NormedAddCommGroup A] (f : ℝ → A)
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem feedbackAverage_eq_interval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (f : ℝ → A) (hf : LocallyIntegrable f volume) (h t : ℝ) :
    feedbackAverage h f t = h⁻¹ • (∫ x in t..t+h, f x) := by
  unfold feedbackAverage MZRaw.prim
  rw [intervalIntegral.integral_interval_sub_left (locInt_interval f hf 0 _) (locInt_interval f hf 0 _)]

theorem feedbackAverage_jensen {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (f : ℝ → A) (hf : LocallyIntegrable f volume)
    (h₂ : LocallyIntegrable (fun x => ‖f x‖^2) volume) (h t : ℝ) (hh : 0<h) :
    ‖feedbackAverage h f t‖^2 ≤
      h⁻¹ * (∫ x in t..t+h, ‖f x‖^2) := by
  let W := Ioc t (t+h)
  have hvol : volume W = ENNReal.ofReal h := by simp [W,Real.volume_Ioc]
  have hfin : volume W ≠ ∞ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hnon : volume W ≠ 0 := by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hh).ne'
  have hmeas : volume.real W=h := by simp [Measure.real,hvol,hh.le]
  have hf₁ : IntegrableOn f W volume :=
    (hf.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hf₂ : IntegrableOn (fun x => ‖f x‖^2) W volume :=
    (h₂.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hcv : ConvexOn ℝ univ (fun x : A => ‖x‖^2) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    calc
      ‖a • x+b • y‖^2 ≤ (a • ‖x‖+b • ‖y‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (convexOn_univ_norm.2 (mem_univ x) (mem_univ y) ha hb hab) 2
      _ ≤ a • ‖x‖^2+b • ‖y‖^2 :=
        (convexOn_pow (𝕜:=ℝ) 2).2 (norm_nonneg x) (norm_nonneg y) ha hb hab
  have he := hcv.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ hnon hfin
    (Filter.Eventually.of_forall fun x => mem_univ (f x)) hf₁ hf₂
  rw [setAverage_eq, setAverage_eq, hmeas] at he
  rw [feedbackAverage_eq_interval f hf, intervalIntegral.integral_of_le (by linarith : t≤t+h),
    intervalIntegral.integral_of_le (by linarith : t≤t+h)]
  exact he

theorem feedbackAverage_integral_sq_le {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [CompleteSpace A] (f : ℝ → A) (hf : LocallyIntegrable f volume)
    (h₂ : LocallyIntegrable (fun x => ‖f x‖^2) volume) (h t : ℝ) (hh : 0<h) (ht : 0≤t) :
    (∫ x in (0:ℝ)..t, ‖feedbackAverage h f x‖^2) ≤ ∫ x in (0:ℝ)..t+h, ‖f x‖^2 := by
  let g := fun x => ‖f x‖^2
  let P : ℝ → ℝ := fun v => ∫ x in (0:ℝ)..v, g x
  have hg (a b : ℝ) : IntervalIntegrable g volume a b := locInt_interval _ h₂ a b
  have hc : Continuous P := intervalIntegral.continuous_primitive hg 0
  have hP : Monotone P := by
    intro x y hxy
    apply sub_nonneg.mp
    change 0≤(∫ v in (0:ℝ)..y, g v)-(∫ v in (0:ℝ)..x, g v)
    rw [intervalIntegral.integral_interval_sub_left (hg 0 y) (hg 0 x)]
    exact intervalIntegral.integral_nonneg hxy (fun _ _ => sq_nonneg _)
  have he (x : ℝ) : ‖feedbackAverage h f x‖^2 ≤ h⁻¹ * (P (x+h)-P x) := by
    dsimp [P]
    rw [intervalIntegral.integral_interval_sub_left (hg 0 (x+h)) (hg 0 x)]
    exact feedbackAverage_jensen f hf h₂ h x hh
  have hB := (feedbackAverage_continuous h f hf).norm.pow 2
  have hCh : Continuous (fun x => P (x+h)) := hc.comp (continuous_id.add continuous_const)
  have hC : Continuous (fun x => h⁻¹ * (P (x+h)-P x)) :=
    continuous_const.mul (hCh.sub hc)
  apply le_trans (intervalIntegral.integral_mono_on ht (hB.intervalIntegrable _ _)
    (hC.intervalIntegrable _ _) (fun x _ => he x))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hCh.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, zero_add,
    intervalIntegral.integral_interval_sub_interval_comm' (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hn : 0 ≤ ∫ x in (0:ℝ)..h, P x := by
    apply intervalIntegral.integral_nonneg hh.le
    intro x hx
    exact (show P 0=0 by simp [P]) ▸ hP hx.1
  have hu : (∫ x in t..t+h,P x) ≤ h*P (t+h) := by
    have hint : IntervalIntegrable P volume t (t+h) := hc.intervalIntegrable _ _
    have hconst : IntervalIntegrable (fun _ : ℝ => P (t+h)) volume t (t+h) := continuous_const.intervalIntegrable _ _
    have he := intervalIntegral.integral_mono_on (show t≤t+h by linarith) hint hconst (fun x hx => hP hx.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using he
  have hm := mul_le_mul_of_nonneg_left (show
      (∫ x in t..t+h,P x)-(∫ x in (0:ℝ)..h,P x) ≤ h*P (t+h) by linarith) (inv_nonneg.mpr hh.le)
  change _ ≤ P (t+h)
  rwa [← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul] at hm

#print axioms feedbackAverage_integral_sq_le
end MZFeedbackUnrestricted
