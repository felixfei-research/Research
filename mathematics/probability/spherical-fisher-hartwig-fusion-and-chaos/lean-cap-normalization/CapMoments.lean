import CapRatio
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace SphericalCap

theorem gamma_envelope (q : ℝ) (hq : -1 < q) :
    IntegrableOn (fun x : ℝ => Real.exp (-x/2)*x^q) (Ioi 0) := by
  have hg := Real.GammaIntegral_convergent (show 0 < q+1 by linarith)
  rw [show q+1-1=q by ring] at hg
  have hi := (integrableOn_Ioi_comp_mul_right_iff
    (fun x : ℝ => Real.exp (-x)*x^q) 0 (show 0 < (1/2:ℝ) by norm_num)).2 (by simpa using hg)
  apply (hi.const_mul ((2:ℝ)^q)).congr
  change ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), (_ : ℝ) = _ 
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx' : 0 < x := hx
  rw [Real.mul_rpow hx'.le (by norm_num)]
  have hh : (2:ℝ)^q * (1/2:ℝ)^q = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2:ℝ)*(1/2)=1 by norm_num, Real.one_rpow]
  rw [show -(x*(1/2:ℝ)) = -x/2 by ring]
  calc
    _ = (Real.exp (-x/2)*x^q) * ((2:ℝ)^q * (1/2:ℝ)^q) := by ring
    _ = _ := by rw [hh,mul_one]

theorem tilted_gamma_limit (c : ℕ) (q : ℝ) (hq : -1 < q) :
    Tendsto (fun n => ∫ x in Ioi (0:ℝ), tilted c n q x) atTop (𝓝 (Real.Gamma (q+1))) := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < q+1), show q+1-1=q by ring]
  apply scaledBeta_weighted_integral c (fun x => x^q) (by fun_prop)
  apply (gamma_envelope q hq).congr_fun _ measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg hx'.le q)]

def cappedWeight (j : ℕ) (a x : ℝ) : ℝ := x^j * (max 1 x)^(-a)

theorem capped_gamma_limit (c j : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n => ∫ x in Ioi (0:ℝ), scaledBeta c n x * cappedWeight j a x) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), Real.exp (-x) * cappedWeight j a x)) := by
  apply scaledBeta_weighted_integral c (cappedWeight j a) (by unfold cappedWeight; fun_prop)
  apply (gamma_envelope (j:ℝ) (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg j))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold cappedWeight
    fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : 0 < x := hx
    have hmx : 0 < max 1 x := zero_lt_one.trans_le (le_max_left 1 x)
    have hc : (max 1 x)^(-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 x) (neg_nonpos.mpr ha)
    rw [Real.norm_eq_abs]
    have hnon : 0 ≤ cappedWeight j a x := mul_nonneg (pow_nonneg hx'.le _) (Real.rpow_nonneg hmx.le _)
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),abs_of_nonneg hnon, Real.rpow_natCast]
    unfold cappedWeight
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hx'.le _) hc) (Real.exp_pos _).le

#print axioms tilted_gamma_limit
#print axioms capped_gamma_limit

theorem actual_capped_ratio_limit (j : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hj : -1 < (j:ℝ)-a) :
    Tendsto (fun n =>
      (∫ x in Ioi (0:ℝ), scaledBeta (j+1) n x * cappedWeight j a x) /
      (∫ x in Ioi (0:ℝ), tilted (j+1) n ((j:ℝ)-a) x)) atTop
      (𝓝 ((∫ x in Ioi (0:ℝ), Real.exp (-x) * cappedWeight j a x) /
        Real.Gamma ((j:ℝ)-a+1))) :=
  (capped_gamma_limit (j+1) j a ha).div (tilted_gamma_limit (j+1) _ hj)
    (Real.Gamma_pos_of_pos (by linarith)).ne'

#print axioms actual_capped_ratio_limit
end SphericalCap
