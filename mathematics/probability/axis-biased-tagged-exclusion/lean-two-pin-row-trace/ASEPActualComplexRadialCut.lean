import ASEPActualGlobalProjectionEnergyContraction
import ASEPActualTwoPinL2Extension
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def phaseUnit (z:ℂ):ℂ := if z=0 then 1 else z/(‖z‖:ℂ)
theorem phaseUnit_norm (z:ℂ):‖phaseUnit z‖=1:=by
  unfold phaseUnit;split_ifs with h
  · simp
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem phaseUnit_mul (z:ℂ):(‖z‖:ℂ)*phaseUnit z=z:=by
  unfold phaseUnit;split_ifs with h
  · simp [h]
  · have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

def radialSoft (t:ℝ) (z:ℂ):ℂ:= ((max (‖z‖-t) 0:ℝ):ℂ)*phaseUnit z

theorem radialSoft_norm (t:ℝ) (z:ℂ):‖radialSoft t z‖=max (‖z‖-t) 0:=by
  unfold radialSoft
  rw [norm_mul,phaseUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]

theorem phase_distance_formula (e d:ℂ) (he:‖e‖=1) (hd:‖d‖=1)
    (a b:ℝ) (ha:0≤a) (hb:0≤b):
    ‖(a:ℂ)*e-(b:ℂ)*d‖^2=(a-b)^2+2*a*b*(1-(e*star d).re):=by
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm]
  rw [norm_mul,norm_mul,he,hd,mul_one,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [show star d=(starRingEnd ℂ) d from rfl]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero]
  ring

theorem radialSoft_lipschitz (t:ℝ) (ht:0≤t) (z w:ℂ):
    ‖radialSoft t z-radialSoft t w‖^2≤‖z-w‖^2:=by
  let r:=‖z‖;let s:=‖w‖;let a:=max (r-t) 0;let b:=max (s-t) 0
  have ha:0≤a:=le_max_right _ _
  have hb:0≤b:=le_max_right _ _
  have har:a≤r:=max_le (sub_le_self _ ht) (norm_nonneg _)
  have hbs:b≤s:=max_le (sub_le_self _ ht) (norm_nonneg _)
  have hdif:(a-b)^2≤(r-s)^2:=by
    rw [←sq_abs (a-b),←sq_abs (r-s)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (softcut_lipschitz r s t)
  have hc:0≤1-(phaseUnit z*star (phaseUnit w)).re:=by
    have h:=Complex.re_le_norm (phaseUnit z*star (phaseUnit w))
    rw [norm_mul,norm_star,phaseUnit_norm,phaseUnit_norm,one_mul] at h
    linarith
  have hab:a*b≤r*s:=mul_le_mul har hbs hb (norm_nonneg _)
  have hscale:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num:0≤(2:ℝ))) hc
  unfold radialSoft
  change ‖(a:ℂ)*phaseUnit z-(b:ℂ)*phaseUnit w‖^2≤_
  rw [phase_distance_formula _ _ (phaseUnit_norm _) (phaseUnit_norm _) _ _ ha hb]
  conv_rhs => rw [←phaseUnit_mul z,←phaseUnit_mul w]
  rw [phase_distance_formula _ _ (phaseUnit_norm _) (phaseUnit_norm _) _ _ (norm_nonneg _) (norm_nonneg _)]
  change (a-b)^2+2*a*b*(1-(phaseUnit z*star (phaseUnit w)).re)≤(r-s)^2+2*r*s*(1-(phaseUnit z*star (phaseUnit w)).re)
  nlinarith

theorem radialSoft_tendsto (z:ℂ) : Tendsto (fun t:ℝ=>radialSoft t z) (𝓝 0) (𝓝 z):=by
  have h:Tendsto (fun t:ℝ=>max (‖z‖-t) 0) (𝓝 0) (𝓝 ‖z‖):=by
    simpa [max_eq_left (norm_nonneg _)] using ((tendsto_const_nhds: Tendsto (fun _:ℝ=>‖z‖) (𝓝 0) (𝓝 ‖z‖)).sub tendsto_id).max (tendsto_const_nhds (x:=(0:ℝ)))
  have hh: Tendsto (fun t:ℝ=>((max (‖z‖-t) 0:ℝ):ℂ)) (𝓝 0) (𝓝 (‖z‖:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa [radialSoft,phaseUnit_mul] using hh.mul (tendsto_const_nhds (x:=phaseUnit z))

#print axioms radialSoft_lipschitz
#print axioms radialSoft_tendsto
end
end ASEPTwoPin
