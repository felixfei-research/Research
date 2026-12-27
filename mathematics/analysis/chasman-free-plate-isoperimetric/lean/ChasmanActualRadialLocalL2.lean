import ChasmanActualAnnularFactorEquation

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 600000

def plateSLWeight (d:ℕ)(r:ℝ):ℝ:=r^(d-1)

lemma plate_radial_weighted_integrability {d:ℕ}(hd:0<d){q:ℝ→ℝ}
    (hI:Integrable q (actualRadialBallMeasure d)):
    IntegrableOn (fun r=>plateSLWeight d r*q r) (Ioc (0:ℝ) 1) volume:=by
  have hD:Measurable (fun r=>ENNReal.ofReal (actualRadialDensity d r)):=by
    unfold actualRadialDensity
    fun_prop
  unfold actualRadialBallMeasure at hI
  have I:Integrable (fun r=>q r*(ENNReal.ofReal (actualRadialDensity d r)).toReal)
      (volume.restrict (Ioc (0:ℝ) 1)):=
    (integrable_withDensity_iff hD (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).mp hI
  have E:(fun r=>q r*(ENNReal.ofReal (actualRadialDensity d r)).toReal)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun r=>(d:ℝ)*actualBallVolume d*(plateSLWeight d r*q r)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hN:0≤actualRadialDensity d r:=by
      unfold actualRadialDensity
      exact mul_nonneg (mul_nonneg (by positivity) (actual_ball_volume_positive d).le) (pow_nonneg hr.1.le _)
    rw [ENNReal.toReal_ofReal hN]
    unfold actualRadialDensity plateSLWeight
    ring
  have hC:0<(d:ℝ)*actualBallVolume d:=mul_pos (by exact_mod_cast hd) (actual_ball_volume_positive d)
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC.ne') _).mp (I.congr E)

lemma plate_radial_weight_positive {d:ℕ}{r:ℝ}(hr:0<r):0<plateSLWeight d r:=
  pow_pos hr _

lemma plate_radial_weight_mono {d:ℕ}{a r:ℝ}(ha:0≤a)(hr:a≤r):
    plateSLWeight d a≤plateSLWeight d r:=pow_le_pow_left₀ ha hr _

/-- L² of the actual factor profile on each compact interval disjoint
from the singular origin. The bound follows from the exact physical
radial mass and the positive lower radial density on that interval. -/
theorem plate_actual_radial_profile_localL2 {d:ℕ}(hd:0<d){ρ:ℝ→ℝ}
    (hρ:Measurable ρ)(hI:Integrable (fun r=>ρ r^2) (actualRadialBallMeasure d))
    {a b:ℝ}(ha:0<a)(hb:b<1):
    MemLp ρ 2 (volume.restrict (Icc a b)):=by
  have J:=plate_radial_weighted_integrability hd hI
  have hSub:Icc a b⊆Ioc (0:ℝ) 1:=fun _ hx=>⟨ha.trans_le hx.1,hx.2.trans hb.le⟩
  have J':Integrable (fun r=>plateSLWeight d r*ρ r^2) (volume.restrict (Icc a b)):=
    J.mono_set hSub
  have hPa:0<plateSLWeight d a:=plate_radial_weight_positive ha
  have K:Integrable (fun r=>(plateSLWeight d a)⁻¹*(plateSLWeight d r*ρ r^2))
      (volume.restrict (Icc a b)):=J'.const_mul _
  have K':Integrable (fun r=>ρ r^2) (volume.restrict (Icc a b)):=by
    apply K.mono' (hρ.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have E:plateSLWeight d a≤plateSLWeight d r:=plate_radial_weight_mono ha.le hr.1
    have E':plateSLWeight d a*ρ r^2≤plateSLWeight d r*ρ r^2:=
      mul_le_mul_of_nonneg_right E (sq_nonneg _)
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hPa).2
    simpa only [mul_comm (ρ r^2) (plateSLWeight d a)] using E' 
  exact (memLp_two_iff_integrable_sq hρ.aestronglyMeasurable).mpr K'

/-- Remove the strictly positive ball-volume factor from the exact
annular scalar distribution equation, with weighted integrability
retained. No canonical regular representative assumed. -/
theorem plate_actual_radial_weighted_equation {d:ℕ}(hd:0<d){ρ:ℝ→ℝ}{z:ℝ}
    (hEq:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→tsupport h⊆Ioo (0:ℝ) 1→
      Integrable (fun r=>ρ r*h r) (actualRadialBallMeasure d) ∧
      Integrable (fun r=>ρ r*plateAnnularOperator d h r) (actualRadialBallMeasure d) ∧
      (∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*plateAnnularOperator d h r))=
        z*(∫r in Ioc (0:ℝ) 1,actualRadialDensity d r*(ρ r*h r))):
    ∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→tsupport h⊆Ioo (0:ℝ) 1→
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*h r)) (Ioc (0:ℝ) 1) volume ∧
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*plateAnnularOperator d h r)) (Ioc (0:ℝ) 1) volume ∧
      (∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*plateAnnularOperator d h r))=
        z*(∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*h r)):=by
  intro h hh hc
  obtain ⟨I,J,E⟩:=hEq h hh hc
  refine ⟨plate_radial_weighted_integrability hd I,plate_radial_weighted_integrability hd J,?_⟩
  let C:ℝ:=(d:ℝ)*actualBallVolume d
  have hC:0<C:=mul_pos (by exact_mod_cast hd) (actual_ball_volume_positive d)
  have hF(q:ℝ→ℝ):(fun r=>actualRadialDensity d r*(ρ r*q r))=
      (fun r=>C*(plateSLWeight d r*(ρ r*q r))):=by
    funext r
    unfold actualRadialDensity plateSLWeight C
    ring
  rw [hF,hF,integral_const_mul,integral_const_mul] at E
  apply mul_left_cancel₀ hC.ne'
  linarith only [E,mul_comm C z,mul_assoc C z (∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*h r))]

#print axioms plate_radial_weighted_integrability
#print axioms plate_actual_radial_profile_localL2
#print axioms plate_actual_radial_weighted_equation
end
end ChasmanFreePlate
