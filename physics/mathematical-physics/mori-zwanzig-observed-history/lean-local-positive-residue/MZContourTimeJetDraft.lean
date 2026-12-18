import MZStripContourDraft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace MZResidue.TimeJet
set_option maxHeartbeats 1200000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def line (a y : ℝ) : ℂ := (a:ℂ)+(y:ℂ)*Complex.I

@[simp] theorem line_re (a y : ℝ) : (line a y).re=a := by simp [line]
@[simp] theorem line_im (a y : ℝ) : (line a y).im=y := by simp [line]
theorem continuous_line (a : ℝ) : Continuous (line a) := by unfold line; fun_prop

noncomputable def jetInput (V : ℂ → F) (a : ℝ) (k : ℕ) (t y : ℝ) : F :=
  Complex.exp (line a y*(t:ℂ)) • ((line a y)^k • V (line a y))

noncomputable def contourJet (V : ℂ → F) (a : ℝ) (k : ℕ) (t : ℝ) : F :=
  (2*Real.pi:ℝ)⁻¹ • ∫ y, jetInput V a k t y

theorem contourJet_zero (V : ℂ → F) (a : ℝ) :
    contourJet V a 0 = inverseContour V a := by
  funext t
  simp [contourJet, jetInput, inverseContour, contourVertical, contourInput] <;> rfl

theorem jetInput_norm (V : ℂ → F) (a : ℝ) (k : ℕ) (t y : ℝ) :
    ‖jetInput V a k t y‖=
      Real.exp (a*t)*(‖line a y‖^k*‖V (line a y)‖) := by
  simp [jetInput,norm_smul,Complex.norm_exp,Complex.mul_re]

private theorem integrable_line_two : Integrable (fun y : ℝ => 1/(1+‖y‖)^2) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ))
    (show (Module.finrank ℝ ℝ : ℝ)<2 by simp)
  convert h using 1
  ext y
  rw [Real.rpow_neg (by positivity),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,one_div]

theorem weighted_line_majorant {a A R : ℝ} {V : ℂ → F}
    (hA : 0≤A) (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) :
    ∃ C≥0,∀ y, ‖line a y‖^k*‖V (line a y)‖≤C/(1+‖y‖)^2 := by
  let R₀ := max 1 R
  have h_comp : IsCompact (Metric.closedBall (0:ℝ) R₀) := isCompact_closedBall _ _
  obtain ⟨D,hD⟩ := h_comp.bddAbove_image
    (f := fun y => (‖line a y‖^k*‖V (line a y)‖)*(1+‖y‖)^2)
    (((((continuous_line a).norm.pow k).mul hc.norm).mul (by fun_prop)).continuousOn)
  let C := max (4*A) D
  refine ⟨C,(show 0≤4*A by positivity).trans (le_max_left _ _),?_⟩
  intro y
  by_cases hy : y∈Metric.closedBall (0:ℝ) R₀
  · exact (le_div_iff₀ (by positivity)).mpr
      ((hD (Set.mem_image_of_mem _ hy)).trans (le_max_right _ _))
  · have hty : R₀≤‖y‖ := by
      have hy' : ¬‖y‖≤R₀ := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
      exact (lt_of_not_ge hy').le
    have hyz : ‖y‖≤‖line a y‖ := by
      simpa only [Real.norm_eq_abs,line_im] using Complex.abs_im_le_norm (line a y)
    have hz := hty.trans hyz
    have h1 := (le_max_left 1 R).trans hz
    have hh : 1+‖y‖≤2*‖line a y‖ := by linarith
    have hp : 0<‖line a y‖ := by linarith
    calc
      _ ≤ ‖line a y‖^2*(A/‖line a y‖^4) :=
        mul_le_mul (pow_le_pow_right₀ h1 hk)
          (h _ (by simp) ((le_max_right _ _).trans hz)) (norm_nonneg _) (by positivity)
      _ = (4*A)/(2*‖line a y‖)^2 := by field_simp <;> ring
      _ ≤ (4*A)/(1+‖y‖)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ ≤ C/(1+‖y‖)^2 := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)

theorem jet_weight_integrable {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) :
    Integrable (fun y => ‖line a y‖^k*‖V (line a y)‖) := by
  obtain ⟨D,hD,hM⟩ := weighted_line_majorant hA h hc hk
  refine (integrable_line_two.const_mul D).mono'
    ((((continuous_line a).norm.pow k).mul hc.norm).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simpa only [mul_one_div] using hM y

theorem jetInput_continuous (V : ℂ → F) (a : ℝ)
    (hc : Continuous (fun y => V (line a y))) (k : ℕ) (t : ℝ) :
    Continuous (jetInput V a k t) :=
  (Complex.continuous_exp.comp ((continuous_line a).mul continuous_const)).smul
    (((continuous_line a).pow k).smul hc)

theorem jetInput_integrable {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) (t : ℝ) :
    Integrable (jetInput V a k t) := by
  refine ((jet_weight_integrable hA h hc hk).const_mul (Real.exp (a*t))).mono'
    ((jetInput_continuous V a hc k t).aestronglyMeasurable) ?_
  exact ae_of_all _ fun y => le_of_eq (jetInput_norm V a k t y)

theorem jetInput_derivative (V : ℂ → F) (a : ℝ) (k : ℕ) (t y : ℝ) :
    HasDerivAt (fun s => jetInput V a k s y) (jetInput V a (k+1) t y) t := by
  let z := line a y
  have he := (((hasDerivAt_id (t:ℂ)).const_mul z).cexp).comp_ofReal (z := t)
  have hd := he.smul_const (z^k • V z)
  convert hd using 1
  simp only [jetInput, z, pow_succ',smul_smul,mul_one,id_eq]
  congr 1
  ring

theorem contourJet_derivative {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k+1≤2) (t : ℝ) :
    HasDerivAt (contourJet V a k) (contourJet V a (k+1) t) t := by
  let B := Real.exp (|a| * (|t|+1))
  have hb : Integrable (fun y => B*(‖line a y‖^(k+1)*‖V (line a y)‖)) :=
    (jet_weight_integrable hA h hc hk).const_mul B
  have hbd : ∀ᵐ y : ℝ ∂volume,∀ w∈Metric.ball t 1,
      ‖jetInput V a (k+1) w y‖≤B*(‖line a y‖^(k+1)*‖V (line a y)‖) := by
    apply ae_of_all
    intro y w hw
    have hw' : |w|≤|t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hw
      have H := abs_add_le (w-t) t
      rw [sub_add_cancel] at H
      linarith
    have hax : a*w≤ |a| *(|t|+1) := by
      calc
        _ ≤ |a*w| := le_abs_self _
        _ = |a| * |w| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hw' (abs_nonneg _)
    rw [jetInput_norm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hax) (by positivity)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := jetInput V a k) (F' := jetInput V a (k+1)) (x₀ := t)
    (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall (fun w => (jetInput_continuous V a hc k w).aestronglyMeasurable))
    (jetInput_integrable hA h hc (by omega : k≤2) t)
    ((jetInput_continuous V a hc (k+1) t).aestronglyMeasurable) hbd hb
    (ae_of_all _ (fun y w _ => jetInput_derivative V a k w y))
  exact HasDerivAt.const_smul ((2*Real.pi:ℝ)⁻¹) hd.2

theorem contourJet_continuous {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) :
    Continuous (contourJet V a k) := by
  unfold contourJet
  apply continuous_const.smul
  apply continuous_iff_continuousAt.mpr
  intro t
  let B := Real.exp (|a| * (|t|+1))
  apply continuousAt_of_dominated (bound := fun y : ℝ =>
    B*(‖line a y‖^k*‖V (line a y)‖))
  · exact Eventually.of_forall (fun w => (jetInput_continuous V a hc k w).aestronglyMeasurable)
  · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with w hw
    apply ae_of_all
    intro y
    have hw' : |w|≤|t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hw
      have H := abs_add_le (w-t) t
      rw [sub_add_cancel] at H
      linarith
    have hax : a*w≤ |a| *(|t|+1) := by
      calc
        _ ≤ |a*w| := le_abs_self _
        _ = |a| * |w| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hw' (abs_nonneg _)
    rw [jetInput_norm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hax) (by positivity)
  · exact (jet_weight_integrable hA h hc hk).const_mul B
  · exact ae_of_all _ (fun y => (jetInput_derivative V a k t y).continuousAt)

theorem contourJet_bound {a A R : ℝ} {V : ℂ → F} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) (t : ℝ) :
    ‖contourJet V a k t‖ ≤ ((2*Real.pi:ℝ)⁻¹ *
      (∫ y, ‖line a y‖^k*‖V (line a y)‖))*Real.exp (a*t) := by
  rw [contourJet,norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq ?_
  simp_rw [jetInput_norm]
  rw [integral_const_mul]
  ring
end MZResidue.TimeJet
