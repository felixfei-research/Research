import ChasmanRadialDistributionConstants

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1100000

/-- Every scalar compact test with vanishing inverse-weight moment
is the flux of another compact smooth test. -/
theorem plate_scalar_flux_primitive {A:ℝ→ℝ}
    (hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1))
    (hPos:∀r∈Ioo (0:ℝ) 1,0<A r)(T:PlateScalarTest)
    (hZ:(∫r in Ioc (0:ℝ) 1,(A r)⁻¹*T.f r)=0):
    ∃P:PlateScalarTest,∀r∈Ioo (0:ℝ) 1,A r*deriv P.f r=T.f r:=by
  let Q:=T.mulLocal (fun r=>(A r)⁻¹) (hA.inv (fun r hr=>(hPos r hr).ne'))
  obtain ⟨P,hP⟩:=plate_scalar_zero_mean_primitive Q hZ
  refine ⟨P,fun r hr=>?_⟩
  rw [hP]
  change A r*((A r)⁻¹*T.f r)=T.f r
  rw [←mul_assoc,mul_inv_cancel₀ (hPos r hr).ne',one_mul]

lemma plate_scalar_flux_inverse_moment_identity {A:ℝ→ℝ}
    (hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1))
    (hPos:∀r∈Ioo (0:ℝ) 1,0<A r)(T:PlateScalarTest):
    (∫r in Ioc (0:ℝ) 1,(A r)⁻¹*(T.mulLocal A hA).f r)=(∫r in Ioc (0:ℝ) 1,T.f r):=by
  apply integral_congr_ae
  filter_upwards [plate_radial_ae_interior] with r hr
  change (A r)⁻¹*(A r*T.f r)=T.f r
  rw [←mul_assoc,inv_mul_cancel₀ (hPos r hr).ne',one_mul]

lemma plate_scalar_flux_annihilate_zero_moment {A w:ℝ→ℝ}
    (hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1))
    (hPos:∀r∈Ioo (0:ℝ) 1,0<A r)
    (hEq:∀T:PlateScalarTest,(∫r in Ioc (0:ℝ) 1,w r*deriv (fun x=>A x*deriv T.f x) r)=0)
    (T:PlateScalarTest)(hZ:(∫r in Ioc (0:ℝ) 1,(A r)⁻¹*T.f r)=0):
    (∫r in Ioc (0:ℝ) 1,w r*deriv T.f r)=0:=by
  obtain ⟨P,hP⟩:=plate_scalar_flux_primitive hA hPos T hZ
  have E:(fun r=>w r*deriv T.f r)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
    (fun r=>w r*deriv (fun x=>A x*deriv P.f x) r):=by
    filter_upwards [plate_radial_ae_interior] with r hr
    have H:(fun x=>A x*deriv P.f x)=ᶠ[𝓝 r] T.f:=
      (isOpen_Ioo.eventually_mem hr).mono (fun x hx=>hP x hx)
    rw [H.deriv_eq]
  rw [integral_congr_ae E,hEq P]

/-- If the quotient of a true weak radial factor annihilates divergence
tests, it has the full regular-plus-singular reduction-of-order
representation as an actual measurable function. No elliptic
regularity theorem is assumed. -/
theorem plate_scalar_divergence_general_solution {A w:ℝ→ℝ}
    (hAM:Measurable A)(hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1))
    (hPos:∀r∈Ioo (0:ℝ) 1,0<A r)(hw:PlateScalarLocallyIntegrable w)
    (hEq:∀T:PlateScalarTest,(∫r in Ioc (0:ℝ) 1,w r*deriv (fun x=>A x*deriv T.f x) r)=0):
    ∃C D:ℝ,w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun r=>C+D*plateInteriorPrimitive (fun x=>(A x)⁻¹) r):=by
  let a:ℝ→ℝ:=fun x=>(A x)⁻¹
  have haM:Measurable a:=hAM.inv
  have ha:ContDiffOn ℝ plateSmoothOrder a (Ioo 0 1):=hA.inv (fun r hr=>(hPos r hr).ne')
  have haI:=plate_scalar_local_integrable_continuous ha.continuousOn
  obtain ⟨T0,hT0,_⟩:=plate_scalar_normalized_test
  let S:=T0.mulLocal A hA
  have hS:(∫r in Ioc (0:ℝ) 1,a r*S.f r)=1:=
    (plate_scalar_flux_inverse_moment_identity hA hPos T0).trans hT0
  let D:ℝ:=∫r in Ioc (0:ℝ) 1,w r*deriv S.f r
  have hF(T:PlateScalarTest):(∫r in Ioc (0:ℝ) 1,w r*deriv T.f r)=
      D*(∫r in Ioc (0:ℝ) 1,a r*T.f r):=by
    let c:ℝ:=∫r in Ioc (0:ℝ) 1,a r*T.f r
    let Q:=T.sub (S.scale c)
    have hZ:(∫r in Ioc (0:ℝ) 1,a r*Q.f r)=0:=by
      change (∫r in Ioc (0:ℝ) 1,a r*(T.sub (S.scale c)).f r)=0
      rw [plate_scalar_weak_pair_sub haI,plate_scalar_weak_pair_scale S c,hS,mul_one]
      exact sub_self _
    have H:=plate_scalar_flux_annihilate_zero_moment hA hPos hEq Q hZ
    change (∫r in Ioc (0:ℝ) 1,w r*deriv (T.sub (S.scale c)).f r)=0 at H
    rw [plate_scalar_test_derivative_sub_scale_pair hw T S c] at H
    change _=D*c
    linarith only [H,mul_comm D c]
  let J:=plateInteriorPrimitive a
  have hJ:=plate_interior_primitive_smooth haM ha
  have hJI:=plate_scalar_local_integrable_const_mul (plate_scalar_local_integrable_continuous hJ.continuousOn) D
  let v:ℝ→ℝ:=fun r=>w r+D*J r
  have hV:PlateScalarLocallyIntegrable v:=plate_scalar_local_integrable_add hw hJI
  have hDV(T:PlateScalarTest):(∫r in Ioc (0:ℝ) 1,v r*deriv T.f r)=0:=by
    have H:=plate_interior_primitive_ibp haM ha T
    have IT:Integrable (fun r=>w r*deriv T.f r) (volume.restrict (Ioc (0:ℝ) 1)):=
      plate_scalar_local_test_integrableOn hw T.derivative
    have IJ:Integrable (fun r=>J r*deriv T.f r) (volume.restrict (Ioc (0:ℝ) 1)):=
      plate_scalar_local_test_integrableOn (plate_scalar_local_integrable_continuous hJ.continuousOn) T.derivative
    change (∫r in Ioc (0:ℝ) 1,(w r+D*J r)*deriv T.f r)=0
    have E:(fun r=>(w r+D*J r)*deriv T.f r)=(fun r=>w r*deriv T.f r+D*(J r*deriv T.f r)):=by funext r;ring
    rw [E,integral_add IT (IJ.const_mul D),integral_const_mul,hF T,H]
    ring
  obtain ⟨C,hC⟩:=plate_scalar_distribution_constant hV hDV
  refine ⟨C,-D,?_⟩
  filter_upwards [hC] with r hr
  change w r=C+(-D)*J r
  change w r+D*J r=C at hr
  linarith only [hr]

/-- The actual scalar radial factor itself has a regular-plus-singular
mode representative. Both coefficients arise from its actual weak
distribution equation and actual radial mass; only exclusion of the
singular coefficient remains. -/
theorem plate_actual_radial_factor_full_reduction {d:ℕ}(hd:2≤d){z:ℝ}{ρ:ℝ→ℝ}
    (hρ:Measurable ρ)(hMass:Integrable (fun r=>ρ r^2) (actualRadialBallMeasure d))
    (hPos:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d z r)
    (hEq:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→tsupport h⊆Ioo (0:ℝ) 1→
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*h r)) (Ioc (0:ℝ) 1) volume ∧
      IntegrableOn (fun r=>plateSLWeight d r*(ρ r*plateAnnularOperator d h r)) (Ioc (0:ℝ) 1) volume ∧
      (∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*plateAnnularOperator d h r))=
        z*(∫r in Ioc (0:ℝ) 1,plateSLWeight d r*(ρ r*h r))):
    ∃C D:ℝ,ρ=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun r=>plateActualGroundMode d z r*
      (C+D*plateInteriorPrimitive (fun x=>(plateGroundWeight d z x)⁻¹) r)):=by
  let g:=plateActualGroundMode d z
  let A:=plateGroundWeight d z
  let w:ℝ→ℝ:=fun r=>ρ r/g r
  have hG:ContDiffOn ℝ plateSmoothOrder g (Ioo 0 1):=
    (plate_actual_bessel_mode_smooth_on_positive (by positivity:0≤(d:ℝ)/2) z 1).1.mono (fun _ hx=>hx.1)
  have hGM:Measurable g:=(show Continuous g from Differentiable.continuous (𝕜:=ℝ) (fun r=>(plate_ground_mode_hasDeriv z r).differentiableAt)).measurable
  have hρI:PlateScalarLocallyIntegrable ρ:=by
    intro a b ha hb
    exact (plate_actual_radial_profile_localL2 (by omega:0<d) hρ hMass ha hb).integrable (by norm_num)
  have hWI:PlateScalarLocallyIntegrable w:=by
    have H:=plate_scalar_local_integrable_mul hρI hGM.inv
      (hG.continuousOn.inv₀ (fun r hr=>(hPos r hr.1 hr.2.le).ne'))
    simpa only [w,div_eq_mul_inv] using H
  have hA:ContDiffOn ℝ plateSmoothOrder A (Ioo 0 1):=
    (plate_ground_weight_smooth d z).mono (fun _ hx=>hx.1)
  have hAP:∀r∈Ioo (0:ℝ) 1,0<A r:=fun r hr=>plate_ground_weight_pos hr.1 (hPos r hr.1 hr.2.le)
  have hW(T:PlateScalarTest):(∫r in Ioc (0:ℝ) 1,w r*deriv (fun x=>A x*deriv T.f x) r)=0:=
    plate_actual_ground_transform_weak hd hPos hEq T
  obtain ⟨C,D,hR⟩:=plate_scalar_divergence_general_solution (plate_ground_weight_measurable d z) hA hAP hWI hW
  refine ⟨C,D,?_⟩
  filter_upwards [hR,ae_restrict_mem measurableSet_Ioo] with r hr hIn
  change ρ r/g r=C+D*plateInteriorPrimitive (fun x=>(A x)⁻¹) r at hr
  have H:= (div_eq_iff (hPos r hIn.1 hIn.2.le).ne').mp hr
  change ρ r=g r*(C+D*plateInteriorPrimitive (fun x=>(A x)⁻¹) r)
  linarith only [H,mul_comm (g r) (C+D*plateInteriorPrimitive (fun x=>(A x)⁻¹) r)]

#print axioms plate_scalar_flux_primitive
#print axioms plate_scalar_divergence_general_solution
#print axioms plate_actual_radial_factor_full_reduction
end
end ChasmanFreePlate
