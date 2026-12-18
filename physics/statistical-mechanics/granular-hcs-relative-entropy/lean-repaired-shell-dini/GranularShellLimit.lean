import GranularCubic
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem thirdMoment_add {f g : Vel→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hF : thirdMomentIntegrable f) (hG : thirdMomentIntegrable g) :
    thirdMomentIntegrable (f+g) := by
  refine (hF.add hG).mono' (by unfold weight3; fun_prop) (ae_of_all _ (fun x=>?_))
  change ‖ |f x+g x| * weight3 x‖ ≤ |f x| * weight3 x+|g x| * weight3 x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (weight3_nonneg _)),← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (weight3_nonneg _)

theorem thirdMoment_smul {f : Vel→ℝ} (hF : thirdMomentIntegrable f) (a : ℝ) :
    thirdMomentIntegrable (a • f) := by
  have h := hF.const_mul |a|
  change Integrable (fun v => |a*f v| * weight3 v) volume
  simpa only [abs_mul,mul_assoc] using h

theorem cubicPair_symm (f g : Vel→ℝ) : cubicPair f g=cubicPair g f := by
  unfold cubicPair
  rw [← integral_prod_swap]
  congr 1
  funext p
  simp only [Prod.swap]
  rw [norm_sub_rev p.2 p.1]
  ring

theorem cubicPair_add_left {f g h : Vel→ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : thirdMomentIntegrable f) (hG : thirdMomentIntegrable g) (hH : thirdMomentIntegrable h) :
    cubicPair (f+g) h=cubicPair f h+cubicPair g h := by
  unfold cubicPair
  rw [← integral_add (cubic_pair_integrable hf hh hF hH) (cubic_pair_integrable hg hh hG hH)]
  congr 1
  funext p
  simp only [Pi.add_apply]
  ring

theorem cubicPair_smul_left (a : ℝ) (f g : Vel→ℝ) :
    cubicPair (a•f) g = a*cubicPair f g := by
  unfold cubicPair
  rw [← integral_const_mul]
  congr 1
  funext p
  change a*f p.1*g p.2*‖p.1-p.2‖^3 = a*(f p.1*g p.2*‖p.1-p.2‖^3)
  ring

theorem cubicPair_add_right {f g h : Vel→ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : thirdMomentIntegrable f) (hG : thirdMomentIntegrable g) (hH : thirdMomentIntegrable h) :
    cubicPair h (f+g)=cubicPair h f+cubicPair h g := by
  rw [cubicPair_symm h, cubicPair_add_left hf hg hh hF hG hH, cubicPair_symm f h,cubicPair_symm g h]

theorem cubicPair_smul_right (a : ℝ) (f g : Vel→ℝ) :
    cubicPair f (a•g) = a*cubicPair f g := by
  rw [cubicPair_symm f, cubicPair_smul_left,cubicPair_symm g f]

theorem cross_normalized_dominated (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    (η f : Vel→ℝ) (hη : Measurable η) (hf : Measurable f)
    (hE : thirdMomentIntegrable η) (hF : thirdMomentIntegrable f) :
    Tendsto (fun j => cubicPair (dilate (R j) η) f/(R j)^3)
      atTop (𝓝 ((∫ v, η v*‖v‖^3)*(∫ v, f v))) := by
  have hR0 j : 0<R j := zero_lt_one.trans_le (hR j)
  have heq j : cubicPair (dilate (R j) η) f/(R j)^3 =
      ∫ p : Vel×Vel, η p.1*f p.2 * ‖p.1-(R j)⁻¹ • p.2‖^3 ∂volume.prod volume := by
    rw [cross_dilation _ (hR0 j) f η hf hη hF hE, mul_div_cancel_left₀ _ (pow_ne_zero _ (hR0 j).ne')]
  simp_rw [heq]
  rw [← integral_prod_mul (μ:=volume) (ν:=volume) (fun v => η v*‖v‖^3) f]
  have hgoal_eq :
      (fun p : Vel×Vel => η p.1*‖p.1‖^3*f p.2) = (fun p => η p.1*f p.2*‖p.1‖^3) := by funext p; ring
  rw [hgoal_eq]
  apply tendsto_integral_of_dominated_convergence
    (fun p : Vel×Vel => 4*((|η p.1| *weight3 p.1)*(|f p.2| *weight3 p.2)))
  · intro j
    exact (show Measurable (fun p : Vel×Vel => η p.1*f p.2*‖p.1-(R j)⁻¹ • p.2‖^3) by fun_prop).aestronglyMeasurable
  · exact (hE.mul_prod hF).const_mul _
  · intro j
    apply ae_of_all
    intro p
    have hr : |(R j)⁻¹|≤1 := by rw [abs_of_pos (inv_pos.mpr (hR0 j))]; exact (inv_le_one₀ (hR0 j)).mpr (hR j)
    have hh := mul_le_mul_of_nonneg_left (cube_scaled_bound p.1 p.2 hr)
      (mul_nonneg (abs_nonneg (η p.1)) (abs_nonneg (f p.2)))
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
    nlinarith only [hh]
  · apply ae_of_all
    intro p
    have h := ((tendsto_inv_atTop_zero.comp hRt).smul_const p.2).const_sub p.1
    have hh := (h.norm.pow 3).const_mul (η p.1*f p.2)
    simpa only [Function.comp_def,zero_smul,sub_zero] using hh

theorem shell_shell_scale (R : ℝ) (hR : 0<R) (η : Vel→ℝ)
    (hη : Measurable η) (hE : thirdMomentIntegrable η) :
    cubicPair (dilate R η) (dilate R η)=R^3*cubicPair η η := by
  have hd : Measurable (dilate R η) := by unfold dilate; fun_prop
  rw [cross_dilation R hR _ _ hd hη (dilate_weight_integrable R hR η hη hE) hE]
  congr 1
  have hi : Integrable (fun p : Vel×Vel => η p.1*dilate R η p.2*‖p.1-R⁻¹ • p.2‖^3) (volume.prod volume) := by
    have ht := dilate_weight_integrable R hR η hη hE
    have hm := cubic_pair_integrable hη hd hE ht
    -- The second factor changes by a fixed scalar, bounded by its cubic weight.
    have hR' : 0≤R⁻¹ := inv_nonneg.mpr hR.le
    have hnorm (p : Vel×Vel) :
        ‖p.1-R⁻¹ • p.2‖^3 ≤ (4*max 1 ((R⁻¹)^3))*weight3 p.1*weight3 p.2 := by
      have he := norm_cube_sub_le p.1 (R⁻¹ • p.2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR',mul_pow] at he
      unfold weight3
      have hb : 0≤max 1 ((R⁻¹)^3) := (show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
      have h1 := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ((R⁻¹)^3)) (show 0≤‖p.1‖^3 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ((R⁻¹)^3)) (show 0≤‖p.2‖^3 by positivity)
      nlinarith only [he,h1,h2,hb,mul_nonneg hb (mul_nonneg (show 0≤‖p.1‖^3 by positivity) (show 0≤‖p.2‖^3 by positivity))]
    refine ((hE.mul_prod ht).const_mul (4*max 1 ((R⁻¹)^3))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hnorm p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  rw [integral_prod _ hi,cubicPair,integral_prod _ (cubic_pair_integrable hη hη hE hE)]
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  simp_rw [mul_assoc]
  rw [integral_const_mul,integral_const_mul,dilate_integral R hR η (fun v => ‖u-R⁻¹ • v‖^3)]
  simp only [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]

end GranularLocal
