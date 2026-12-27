import ChasmanActualSingularModeBounds

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1100000

/-- For every dimension d≥2, including the logarithmically divergent
case d=2, the actual physical radial L² condition excludes the entire
singular branch of the normalized mode representation. -/
theorem plate_actual_singular_coefficient_zero {d:ℕ}(hd:2≤d){z:ℝ}{ρ:ℝ→ℝ}
    (hMass:Integrable (fun r=>ρ r^2) (actualRadialBallMeasure d))
    (hPos:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d z r)
    {C D:ℝ}
    (hR:ρ=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun r=>plateActualGroundMode d z r*
      (C+D*plateInteriorPrimitive (fun x=>(plateGroundWeight d z x)⁻¹) r))):
    D=0:=by
  by_contra hD
  obtain ⟨δ,hδ,hδ1,hLin⟩:=plate_actual_ground_mode_linear_near_zero d z
  let L:ℝ:=plateSingularC d* |D|
  have hL:0<L:=mul_pos (plate_singular_C_positive d) (abs_pos.mpr hD)
  let K:ℝ:=L/4
  have hK:0<K:=by dsimp [K];positivity
  let ε:=min (δ/4) (min (1/8) (L/(2*(|C|+1))))
  have hε:0<ε:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε1:ε≤1/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hε2:ε≤δ/4:=min_le_left _ _
  have hε3:ε≤L/(2*(|C|+1)):=(min_le_right _ _).trans (min_le_right _ _)
  have hs:Ioc (0:ℝ) ε⊆Ioo (0:ℝ) 1:=fun r hr=>⟨hr.1,by linarith [hr.2]⟩
  have hs':Ioc (0:ℝ) ε⊆Ioc (0:ℝ) 1:=fun r hr=>⟨hr.1,(hs hr).2.le⟩
  have hR':ρ=ᵐ[volume.restrict (Ioc (0:ℝ) ε)] (fun r=>plateActualGroundMode d z r*
      (C+D*plateInteriorPrimitive (fun x=>(plateGroundWeight d z x)⁻¹) r)):=
    ae_mono (Measure.restrict_mono hs le_rfl) hR
  have hI:Integrable (fun r=>plateSLWeight d r*ρ r^2) (volume.restrict (Ioc (0:ℝ) ε)):=
    (plate_radial_weighted_integrability (by omega:0<d) hMass).mono_set hs'
  have hDom:∀ᵐr∂volume.restrict (Ioc (0:ℝ) ε),
    ‖K^2*r⁻¹‖≤plateSLWeight d r*ρ r^2:=by
    filter_upwards [hR',ae_restrict_mem measurableSet_Ioc] with r hr hIn
    have hr0:0<r:=hIn.1
    have hr1:r≤1:=(hs hIn).2.le
    have hrδ:2*r<δ:=by linarith [hIn.2,hε2]
    have hrHalf:2*r≤1/2:=by linarith [hIn.2,hε1]
    have hrs:r<δ:=by linarith
    let J:=plateInteriorPrimitive (fun x=>(plateGroundWeight d z x)⁻¹) r
    have hJ:plateSingularC d/r^d≤ -J:=plate_actual_singular_primitive_lower hd hPos hδ hδ1.le hLin hr0 hrδ hrHalf
    have hp:0<plateSingularC d/r^d:=div_pos (plate_singular_C_positive d) (pow_pos hr0 _)
    have hJneg:J<0:=by linarith
    have HD:L/r^d≤|D*J|:=by
      rw [abs_mul,abs_of_neg hJneg]
      have E:=mul_le_mul_of_nonneg_left hJ (abs_nonneg D)
      unfold L
      linarith only [E,show plateSingularC d* |D|/r^d=|D| *(plateSingularC d/r^d) by ring]
    have hpow:r^d≤r:=by
      simpa using (pow_le_pow_of_le_one hr0.le hr1 (show 1≤d by omega))
    have P:r^d≤L/(2*(|C|+1)):=hpow.trans (hIn.2.trans hε3)
    have hCC:2*(|C|+1)≤L/r^d:=by
      have E: r^d*(2*(|C|+1))≤L:=(le_div_iff₀ (by positivity:0<2*(|C|+1))).mp P
      apply (le_div_iff₀ (pow_pos hr0 _)).mpr
      linarith only [E,mul_comm (r^d) (2*(|C|+1))]
    have hA:|D*J| - |C| ≤|C+D*J|:=by
      have E:=abs_sub_abs_le_abs_sub (D*J) (-C)
      simpa [abs_neg,sub_neg_eq_add,add_comm] using E
    have hAbs:L/(2*r^d)≤|C+D*J|:=by
      have E:L/(2*r^d)=(L/r^d)/2:=by ring
      rw [E]
      linarith only [hA,HD,hCC]
    have hG:=hPos r hr0 hr1
    have hGmin:r/2≤plateActualGroundMode d z r:=(hLin r hr0 hrs).1
    have hρ:ρ r=plateActualGroundMode d z r*(C+D*J):=hr
    have hLB:K/plateSLWeight d r≤|ρ r|:=by
      rw [hρ,abs_mul,abs_of_pos hG]
      have H:=mul_le_mul hGmin hAbs (by positivity:L/(2*r^d)≥0) hG.le
      have E:K/plateSLWeight d r=(r/2)*(L/(2*r^d)):=by
        unfold K plateSLWeight
        have hd':d-1+1=d:=by omega
        have hp:r^d=r^(d-1)*r:=by nth_rw 1 [←hd'];rw [pow_succ]
        rw [hp]
        field_simp [hr0.ne']
        <;> ring
      rw [E]
      exact H
    have hP:0<plateSLWeight d r:=plate_radial_weight_positive hr0
    have hPsmall:plateSLWeight d r≤r:=by
      unfold plateSLWeight
      simpa using (pow_le_pow_of_le_one hr0.le hr1 (show 1≤d-1 by omega))
    have hSq:(K/plateSLWeight d r)^2≤ρ r^2:=by
      rw [←sq_abs (ρ r)]
      exact (sq_le_sq₀ (div_nonneg hK.le hP.le) (abs_nonneg _)).2 hLB
    have HH:=mul_le_mul_of_nonneg_left hSq hP.le
    have E:plateSLWeight d r*(K/plateSLWeight d r)^2=K^2/plateSLWeight d r:=by
      field_simp [hP.ne']
    rw [E] at HH
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg K) (inv_nonneg.mpr hr0.le))]
    have hh:K^2*r⁻¹≤K^2/plateSLWeight d r:=by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hr0 hP).2 hPsmall) (sq_nonneg K)
    exact hh.trans HH
  have I:Integrable (fun r=>K^2*r⁻¹) (volume.restrict (Ioc (0:ℝ) ε)):=
    hI.mono' ((measurable_const.mul measurable_id.inv).aestronglyMeasurable) hDom
  have I':IntegrableOn (fun r:ℝ=>r⁻¹) (Ioc (0:ℝ) ε) volume:=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hK.ne')) _).mp I
  exact plate_inv_not_integrable_near_zero hε I'

/-- Actual physical radial factor is the regular normalized Bessel
mode alone, with no assumed classical regularity and no singular
mode. -/
theorem plate_actual_radial_factor_regular {d:ℕ}(hd:2≤d){z:ℝ}{ρ:ℝ→ℝ}
    (hρ:Measurable ρ)(hMass:Integrable (fun r=>ρ r^2) (actualRadialBallMeasure d))
    (hPos:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d z r)
    (hEq:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→tsupport h⊆Ioo (0:ℝ) 1→
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*h r)) (Ioc (0:ℝ) 1) volume ∧
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*plateAnnularOperator d h r)) (Ioc (0:ℝ) 1) volume ∧
      (∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*plateAnnularOperator d h r))=
        z*(∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*h r))):
    ∃C:ℝ,ρ=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun r=>C*plateActualGroundMode d z r):=by
  obtain ⟨C,D,hR⟩:=plate_actual_radial_factor_full_reduction hd hρ hMass hPos hEq
  have hD:=plate_actual_singular_coefficient_zero hd hMass hPos hR
  refine ⟨C,?_⟩
  simpa [hD,mul_comm] using hR

#print axioms plate_actual_singular_coefficient_zero
#print axioms plate_actual_radial_factor_regular
end
end ChasmanFreePlate
