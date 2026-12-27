import FrohlichActualDensityTriangle
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

theorem actual_scale_density_lower (rho B:ℝ)(hrho:0≤rho)(hB:0<B)
    (h l:ℝ→ℝ)
    (hh:∀ r,0<r→0≤h r)(hl:∀ r,0<r→0≤l r)
    (hle:∀ r,0<r→l r≤B*(r⁻¹)^3)
    (htri:∀ r,0<r→Real.sqrt rho≤Real.sqrt (l r)+Real.sqrt (h r)):
    ENNReal.ofReal (rho^(5/3:ℝ)/(32*(4*B)^(2/3:ℝ)))≤
      ∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal ((r⁻¹)^3*h r):=by
  rcases eq_or_lt_of_le hrho with hz|hpos
  · simp [←hz,Real.zero_rpow (by norm_num : (5/3:ℝ)≠0)]
  let R:ℝ:=(4*B/rho)^(1/3:ℝ)
  have hR:0<R:=Real.rpow_pos_of_pos (by positivity) _
  have hR3:R^3=4*B/rho:=by
    unfold R
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity :0≤4*B/rho)]
    norm_num
  have hmain(r:ℝ)(hr:r∈Ioc R (2*R)):
      ENNReal.ofReal (rho/(4*(2*R)^3))≤ENNReal.ofReal ((r⁻¹)^3*h r):=by
    have hp:0<r:=hR.trans hr.1
    have hi:(r⁻¹)^3≤(R⁻¹)^3:=pow_le_pow_left₀ (by positivity) (inv_anti₀ hR hr.1.le) _
    have hL:l r≤rho/4:=by
      have H: B*(R⁻¹)^3=rho/4:=by rw [inv_pow,hR3];field_simp [hB.ne',hpos.ne']
      exact ((hle r hp).trans (mul_le_mul_of_nonneg_left hi hB.le)).trans_eq H
    have Hsq:Real.sqrt (rho/4)=Real.sqrt rho/2:=by rw [Real.sqrt_div hrho];norm_num
    have hs:=Real.sqrt_le_sqrt hL
    rw [Hsq] at hs
    have hh1:Real.sqrt rho/2≤Real.sqrt (h r):=by linarith [htri r hp]
    have hh2:=pow_le_pow_left₀ (show 0≤Real.sqrt rho/2 by positivity) hh1 2
    rw [div_pow,Real.sq_sqrt hrho,Real.sq_sqrt (hh r hp)] at hh2
    norm_num at hh2
    have hInv:((2*R)⁻¹)^3≤(r⁻¹)^3:=pow_le_pow_left₀ (by positivity) (inv_anti₀ hp hr.2) _
    apply ENNReal.ofReal_le_ofReal
    calc
      _=((2*R)⁻¹)^3*(rho/4):=by rw [inv_pow];ring
      _≤(r⁻¹)^3*h r:=mul_le_mul hInv hh2 (by positivity) (by positivity)
  have Hsub:Ioc R (2*R)⊆Ioi (0:ℝ):=fun r hr=>hR.trans hr.1
  have H:= (lintegral_mono (μ:=volume.restrict (Ioc R (2*R))) (f:=fun _=>ENNReal.ofReal (rho/(4*(2*R)^3)))
    (g:=fun r=>ENNReal.ofReal ((r⁻¹)^3*h r)))
  have H1:(∫⁻ r in Ioc R (2*R),ENNReal.ofReal (rho/(4*(2*R)^3)))≤
      ∫⁻ r in Ioc R (2*R),ENNReal.ofReal ((r⁻¹)^3*h r):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume)] with r hr
    exact hmain r hr
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,show 2*R-R=R by ring,←ENNReal.ofReal_mul (by positivity)] at H1
  have he:rho/(4*(2*R)^3)*R=rho/(32*R^2):=by field_simp [hR.ne'];ring
  rw [he] at H1
  have hR2:R^2=(4*B)^(2/3:ℝ)/rho^(2/3:ℝ):=by
    unfold R
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity :0≤4*B/rho)]
    norm_num
    rw [Real.div_rpow (by positivity) hrho]
  have hpow:rho*rho^(2/3:ℝ)=rho^(5/3:ℝ):=by
    nth_rw 1 [←Real.rpow_one rho]
    rw [←Real.rpow_add hpos]
    norm_num
  have he2:rho/(32*R^2)=rho^(5/3:ℝ)/(32*(4*B)^(2/3:ℝ)):=by
    rw [hR2,←hpow]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hpos (2/3:ℝ)),
      ne_of_gt (Real.rpow_pos_of_pos (show 0<4*B by positivity) (2/3:ℝ))]
  rw [he2] at H1
  exact H1.trans (lintegral_mono_set Hsub)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_scale_density_lower
