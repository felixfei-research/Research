import GranularContinuity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def weight3 (v : Vel) : ℝ := 1+‖v‖^3

def thirdMomentIntegrable (f : Vel→ℝ) : Prop :=
  Integrable (fun v => |f v| * weight3 v) volume

noncomputable def cubicPair (f g : Vel→ℝ) : ℝ :=
  ∫ p : Vel×Vel, f p.1*g p.2*‖p.1-p.2‖^3 ∂volume.prod volume

noncomputable def dilate (R : ℝ) (η : Vel→ℝ) (v : Vel) : ℝ :=
  (R^3)⁻¹ * η (R⁻¹ • v)

theorem weight3_nonneg (v : Vel) : 0≤weight3 v := by unfold weight3; positivity

theorem norm_cube_sub_le (u v : Vel) :
    ‖u-v‖^3 ≤ 4*(‖u‖^3+‖v‖^3) := by
  calc
    _ ≤ (‖u‖+‖v‖)^3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (‖u‖-‖v‖)) (show 0≤‖u‖+‖v‖ by positivity)]

theorem cube_scaled_bound (u w : Vel) {r : ℝ} (hr : |r|≤1) :
    ‖u-r • w‖^3 ≤ 4*weight3 u*weight3 w := by
  have hw : ‖r • w‖≤‖w‖ := by rw [norm_smul,Real.norm_eq_abs]; nlinarith only
      [mul_le_mul_of_nonneg_right hr (norm_nonneg w)]
  have hb := pow_le_pow_left₀ (norm_nonneg _) hw 3
  have hu := norm_cube_sub_le u (r • w)
  unfold weight3
  nlinarith only [hu,hb,mul_nonneg (show 0≤‖u‖^3 by positivity) (show 0≤‖w‖^3 by positivity)]

theorem dilate_integral (R : ℝ) (hR : 0<R) (η H : Vel→ℝ) :
    (∫ v, dilate R η v * H v) = ∫ x, η x * H (R • x) := by
  let f (v : Vel) := dilate R η v * H v
  have hdim : Module.finrank ℝ Vel = 3 := by simp [Vel,EuclideanSpace]
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure Vel) f R (hR:=hR.le)
  rw [hdim,smul_eq_mul] at hh
  have he : (fun x => f (R • x)) = fun x => (R^3)⁻¹*(η x * H (R • x)) := by
    funext x
    unfold f dilate
    rw [smul_smul,inv_mul_cancel₀ hR.ne', one_smul]
    ring
  rw [he,integral_const_mul] at hh
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hR.ne')) hh).symm

theorem dilate_weight_integrable (R : ℝ) (hR : 0<R) (η : Vel→ℝ)
    (hη : Measurable η) (hI : thirdMomentIntegrable η) :
    thirdMomentIntegrable (dilate R η) := by
  let f (v : Vel) := |dilate R η v| * weight3 v
  change Integrable f volume
  apply (integrable_comp_smul_iff (volume : Measure Vel) f hR.ne').mp
  have hm : Measurable (fun x => f (R • x)) := by unfold f dilate weight3; fun_prop
  refine (hI.const_mul ((R^3)⁻¹*max 1 (R^3))).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun x => ?_))
  have hb : 1+R^3*‖x‖^3 ≤ max 1 (R^3)*(1+‖x‖^3) := by
    nlinarith only [le_max_left (1:ℝ) (R^3),
      mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (R^3)) (show 0≤‖x‖^3 by positivity)]
  have h0 : 0≤(R^3)⁻¹ := by positivity
  unfold f dilate weight3
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_smul,Real.norm_eq_abs,
    abs_of_pos hR,smul_smul, inv_mul_cancel₀ hR.ne',one_smul,abs_mul,abs_of_nonneg h0,mul_pow]
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg h0 (abs_nonneg (η x)))
  nlinarith only [hh]

theorem cubic_pair_integrable {f g : Vel→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : thirdMomentIntegrable f) (hG : thirdMomentIntegrable g) :
    Integrable (fun p : Vel×Vel => f p.1*g p.2*‖p.1-p.2‖^3) (volume.prod volume) := by
  have hdom := (hF.mul_prod hG).const_mul (4:ℝ)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  have hd := cube_scaled_bound p.1 p.2 (r:=1) (by norm_num)
  rw [one_smul] at hd
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem cross_dilation (R : ℝ) (hR : 0<R) (f η : Vel→ℝ)
    (hf : Measurable f) (hη : Measurable η) (hF : thirdMomentIntegrable f) (hE : thirdMomentIntegrable η) :
    
    cubicPair (dilate R η) f =
      R^3*(∫ p : Vel×Vel, η p.1*f p.2 * ‖p.1 - R⁻¹ • p.2‖^3 ∂volume.prod volume) := by
  let S := dilate R η
  have hS : Measurable S := by unfold S dilate; fun_prop
  have hSi := dilate_weight_integrable R hR η hη hE
  have hi := cubic_pair_integrable hS hf hSi hF
  unfold cubicPair
  rw [integral_prod_symm _ hi]
  have hi' : Integrable (fun p : Vel×Vel => η p.1*f p.2*‖p.1 - R⁻¹ • p.2‖^3) (volume.prod volume) := by
    have hm : Integrable (fun p : Vel×Vel => η p.1*f p.2*‖R • p.1 - p.2‖^3) (volume.prod volume) := by
      have hbb : ∀ u v : Vel, ‖R • u-v‖^3 ≤ (4*max 1 (R^3))*weight3 u*weight3 v := by
        intro u v
        have hh := norm_cube_sub_le (R • u) v
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow] at hh
        unfold weight3
        let b := max 1 (R^3)
        have hb : 0≤b := (show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
        have h₁ := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (R^3)) (show 0≤‖u‖^3 by positivity)
        have h₂ := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (R^3)) (show 0≤‖v‖^3 by positivity)
        nlinarith only [hh,h₁,h₂,hb,mul_nonneg hb (mul_nonneg (show 0≤‖u‖^3 by positivity) (show 0≤‖v‖^3 by positivity))]
      refine ((hE.mul_prod hF).const_mul (4*max 1 (R^3))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
      simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hbb p.1 p.2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    have he (u v : Vel) : ‖R • u-v‖^3 = R^3*‖u-R⁻¹ •v‖^3 := by
      rw [← show R • (u-R⁻¹ •v) = R • u-v by rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
    have hm' := hm.const_mul ((R^3)⁻¹)
    convert hm' using 1
    funext p
    rw [he]
    field_simp
  rw [integral_prod_symm _ hi', ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun w => ?_)
  have h := dilate_integral R hR η (fun v => f w * ‖v-w‖^3)
  simp_rw [mul_assoc]
  rw [h,← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [← show R • (u-R⁻¹ •w) = R • u-w by rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
  ring

end GranularLocal
