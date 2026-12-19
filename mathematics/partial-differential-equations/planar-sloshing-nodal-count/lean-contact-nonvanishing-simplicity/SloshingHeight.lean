import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Metric
open scoped Topology
namespace SloshingContact

noncomputable def heightMeasure : Measure ℝ := volume.restrict (Ioi 0)
noncomputable def heightWeight (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, (b t / Real.pi) / (t-x)^2 ∂heightMeasure

noncomputable def heightSlope (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, (2*b t/Real.pi)/(t-x)^3 ∂heightMeasure

theorem integrable_shifted_inverse_square {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => ((t+a)^2)⁻¹) heightMeasure := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ => -(t+a)⁻¹) (a := 0) (l := 0)
  · intro t ht
    have hta : 0 < t+a := add_pos_of_nonneg_of_pos ht ha
    convert (((hasDerivAt_id t).add_const a).inv hta.ne').neg using 1 ;
      simp [div_eq_mul_inv]
  · intro t ht
    positivity
  · have hh : Tendsto (fun t : ℝ => t + a) atTop atTop :=
      tendsto_atTop_add_const_right _ a tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp hh).neg

theorem height_deriv_positive (b : ℝ → ℝ) (hb : Measurable b)
    (hB : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B)
    (hpos : 0 < heightMeasure (Function.support b))
    {x : ℝ} (hx : x < 0) :
    0 < heightWeight b x ∧ 0 < heightSlope b x ∧
      HasDerivAt (heightWeight b) (heightSlope b x) x ∧ ContinuousAt (heightSlope b) x := by
  obtain ⟨B,hB⟩ := hB
  let a := -x/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hBall {y : ℝ} (hy : y ∈ ball x a) : y ≤ -a := by
    have hh := (abs_lt.mp (by simpa [Real.dist_eq] using hy : |y-x| < a)).2
    dsimp [a] at *
    linarith
  have hmem : ∀ᵐ t ∂heightMeasure, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  let F := fun y t : ℝ => (b t / Real.pi) / (t-y)^2
  let D := fun y t : ℝ => (2*b t / Real.pi) / (t-y)^3
  have mh (y : ℝ) : AEStronglyMeasurable (F y) heightMeasure := by
    dsimp [F]; exact ((hb.div_const _).div ((measurable_id.sub_const _).pow_const _)).aestronglyMeasurable
  have md (y : ℝ) : AEStronglyMeasurable (D y) heightMeasure := by
    dsimp [D]; exact (((hb.const_mul _).div_const _).div ((measurable_id.sub_const _).pow_const _)).aestronglyMeasurable
  have hnorm (y t : ℝ) (hy : y ≤ -a) (ht : t ∈ Ioi (0:ℝ)) :
      ‖F y t‖ ≤ B / Real.pi * ((t+a)^2)⁻¹ := by
    have ht0 : 0 < t := ht
    have hb0 := (hB t ht).1
    have hB0 := hb0.trans (hB t ht).2

    have h₁ : 0 < t+a := add_pos ht0 ha
    have h₂ : t+a ≤ t-y := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
    dsimp [F]
    conv_lhs => rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ h₁.le h₂ 2)) (by positivity) |>.trans'
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hB t ht).2 Real.pi_pos.le) (by positivity))
  have hi : Integrable (F x) heightMeasure := by
    apply ((integrable_shifted_inverse_square ha).const_mul (B/Real.pi)).mono' (mh x)
    filter_upwards [hmem] with t ht
    exact hnorm x t (by dsimp [a]; linarith) ht
  have hd (y t : ℝ) (hy : y ≤ -a) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivAt (fun y => F y t) (D y t) y := by
    have ht' : 0 < t-y := by have := add_pos ht ha; linarith
    have hlin : HasDerivAt (fun z : ℝ => t-z) (-1) y := by
      simpa using (hasDerivAt_const y t).sub (hasDerivAt_id y)
    convert (hlin.pow 2 |>.inv (pow_ne_zero 2 ht'.ne') |>.const_mul (b t/Real.pi)) using 1
    dsimp [D]
    field_simp
  have hdb (y t : ℝ) (hy : y ≤ -a) (ht : t ∈ Ioi (0:ℝ)) :
      ‖D y t‖ ≤ (2*B/Real.pi/a) * ((t+a)^2)⁻¹ := by
    have ht0 : 0 < t := ht
    have hb0 := (hB t ht).1
    have h₁ : 0 < t+a := add_pos ht0 ha
    have h₂ : t+a ≤ t-y := by linarith
    have h₃ : 0 < t-y := h₁.trans_le h₂
    have hb' := hB t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [D]; positivity)]
    dsimp [D]
    have he : a*(t+a)^2 ≤ (t-y)^3 := by
      calc
        _ ≤ (t-y)*(t-y)^2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ h₁.le h₂ 2) (by positivity) h₃.le
        _ = _ := by ring
    calc
      _ ≤ (2*B/Real.pi)/(t-y)^3 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) (by positivity)
      _ ≤ (2*B/Real.pi)/(a*(t+a)^2) := div_le_div_of_nonneg_left (by have : 0 ≤ B := hb0.trans hb'.2; positivity) (by positivity) he
      _ = _ := by rw [← div_div, div_eq_mul_inv (2*B/Real.pi/a)]
  have hs := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := heightMeasure)
    (F := F) (F' := D) (x₀ := x) (bound := fun t => (2*B/Real.pi/a)*((t+a)^2)⁻¹)
    ha (Filter.Eventually.of_forall mh) hi (md x)
    (hmem.mono fun t ht y hy => hdb y t (hBall hy) ht)
    ((integrable_shifted_inverse_square ha).const_mul _)
    (hmem.mono fun t ht y hy => hd y t (hBall hy) ht)
  refine ⟨?_, ?_, hs.2, ?_⟩
  · apply (integral_pos_iff_support_of_nonneg_ae ?_ hi).2
    · have he : Function.support (F x) =ᵐ[heightMeasure] Function.support b :=
        hmem.mono fun t ht => by
          have ht0 : 0 < t := ht
          have ht' : 0 < t-x := by linarith
          apply propext
          change F x t ≠ 0 ↔ b t ≠ 0
          simp [F, Real.pi_ne_zero, ht'.ne']
      rwa [measure_congr he]
    · filter_upwards [hmem] with t ht
      dsimp [F]
      have hp := (hB t ht).1
      positivity
  · apply (integral_pos_iff_support_of_nonneg_ae ?_ hs.1).2
    · have he : Function.support (D x) =ᵐ[heightMeasure] Function.support b :=
        hmem.mono fun t ht => by
          have ht0 : 0 < t := ht
          have ht' : 0 < t-x := by linarith
          apply propext
          change D x t ≠ 0 ↔ b t ≠ 0
          simp [D, Real.pi_ne_zero, ht'.ne']
      rwa [measure_congr he]
    · filter_upwards [hmem] with t ht
      dsimp [D]
      have hp := (hB t ht).1
      have ht0 : 0 < t := ht
      have ht' : 0 < t-x := by linarith
      positivity

  · change Tendsto (fun y => ∫ t, D y t ∂heightMeasure) (𝓝 x) (𝓝 (∫ t, D x t ∂heightMeasure))
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun t => (2*B/Real.pi/a) * ((t+a)^2)⁻¹)
      (Eventually.of_forall md)
    · filter_upwards [ball_mem_nhds x ha] with y hy
      exact hmem.mono fun t ht => hdb y t (hBall hy) ht
    · exact (integrable_shifted_inverse_square ha).const_mul _
    · filter_upwards [hmem] with t ht
      have ht0 : 0 < t := ht
      have hden : (t-x)^3 ≠ 0 := pow_ne_zero 3 (by linarith)
      exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 3) hden).tendsto

end SloshingContact
