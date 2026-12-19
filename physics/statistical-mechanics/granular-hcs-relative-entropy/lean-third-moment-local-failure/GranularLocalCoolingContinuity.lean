import GranularLocalProximity
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

theorem cubic_pair_third_bound {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    |cubicPair f g| ≤ 4*thirdWeightedDistance f*thirdWeightedDistance g := by
  unfold cubicPair thirdWeightedDistance
  refine abs_integral_le_integral_abs.trans ?_
  rw [mul_assoc, ← integral_prod_mul, ← integral_const_mul]
  apply integral_mono ((cubic_pair_integrable hf.meas hg.meas hf.third hg.third).abs)
    ((hf.third.mul_prod hg.third).const_mul (4:ℝ))
  intro p
  change |f p.1*g p.2*‖p.1-p.2‖^3| ≤ 4*((|f p.1| *weight3 p.1)*(|g p.2| *weight3 p.2))
  have hd := cube_scaled_bound p.1 p.2 (r := 1) (by norm_num)
  rw [one_smul] at hd
  simp only [abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem third_profile_sub {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    ThirdMomentProfile (f-g) := by
  convert hf.add (hg.smul (-1)) using 1
  ext v
  simp [sub_eq_add_neg]

theorem physical_cooling_third_lipschitz (e : ℝ) {f g : Vel→ℝ}
    (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    |cooling e f-cooling e g| ≤
      4*|collisionConstant e/3| *(thirdWeightedDistance f+thirdWeightedDistance g)*
        thirdWeightedDistance (f-g) := by
  have hfg := third_profile_sub hf hg
  have he : cubicPair f f-cubicPair g g=cubicPair (f-g) f+cubicPair g (f-g) := by
    have h₁ := cubicPair_add_left hfg.meas hg.meas hf.meas hfg.third hg.third hf.third
    have h₂ := cubicPair_add_right hg.meas hfg.meas hg.meas hg.third hfg.third hg.third
    rw [sub_add_cancel] at h₁
    rw [show g+(f-g)=f by abel] at h₂
    linarith only [h₁,h₂]
  unfold cooling
  rw [← mul_sub,he,abs_mul]
  have hh := (abs_add_le (cubicPair (f-g) f) (cubicPair g (f-g))).trans
    (add_le_add (cubic_pair_third_bound hfg hf) (cubic_pair_third_bound hg hfg))
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)

theorem physical_cooling_near_profile (e : ℝ) {f g : Vel→ℝ}
    (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) (h : thirdWeightedDistance (f-g)≤1) :
    |cooling e f-cooling e g| ≤
      (4*|collisionConstant e/3| *(1+2*thirdWeightedDistance g))*
        thirdWeightedDistance (f-g) := by
  have hb := thirdWeightedDistance_add (third_profile_sub hf hg) hg
  rw [sub_add_cancel] at hb
  have hc : thirdWeightedDistance f+thirdWeightedDistance g≤1+2*thirdWeightedDistance g := by
    linarith only [hb,h]
  refine (physical_cooling_third_lipschitz e hf hg).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) (abs_nonneg _)))
    (thirdWeightedDistance_nonneg _)

end GranularLocal
