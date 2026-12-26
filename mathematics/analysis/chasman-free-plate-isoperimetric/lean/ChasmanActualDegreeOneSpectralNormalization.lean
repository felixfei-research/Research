import ChasmanActualWeakGraphUniqueness

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

def explicitUnnormalizedRho (d:ℕ)(s τ u v:ℝ)(r:ℝ):ℝ:=
  u*actualBesselMode ((d:ℝ)/2) (-s) 1 r+
  v*actualBesselMode ((d:ℝ)/2) (s+τ) 1 r

theorem plate_weakH2_const_mul {d:ℕ}{Ω:Set (Fin d→ℝ)}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}
    {H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (a:ℝ)(hH:PlateWeakH2 Ω F G H):
    PlateWeakH2 Ω (fun x=>a*F x) (fun j x=>a*G j x) (fun j k x=>a*H j k x):=
  ⟨hH.1.const_mul a,fun j=>(hH.2.1 j).const_mul a,fun j k=>(hH.2.2.1 j k).const_mul a,
    fun j=>plate_weak_partial_const_mul (hH.2.2.2.1 j) a,
    fun j k=>plate_weak_partial_const_mul (hH.2.2.2.2 j k) a⟩

/-- If an actual first variational mode has the standard regular
degree-one Bessel representation (with UNNORMALIZED coefficients)
and its standard natural normal-moment condition, then its ordinary
coefficient is nonzero, the common positive mixing ratio is forced,
and the previously missing free-shear equation FOLLOWS from the
actual weak H² energy, without assuming any shear boundary equation
or any actual first-degree-one spectral selection. -/
theorem plate_actual_shear_from_regular_degree_one_minimizer
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hFirst:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,F x^2))
    (i:Fin d)(u v:ℝ)(hn:u≠0∨v≠0)
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>actualRadialTrial (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i))
    (hMoment:u*explicitBesselNormalMoment d (-actualBallFrequency d σ τ) (((d:ℝ)-1)*σ)+
      v*explicitBesselNormalMoment d (actualBallFrequency d σ τ+τ) (((d:ℝ)-1)*σ)=0):
    u≠0 ∧ 0<explicitBallGamma d (actualBallFrequency d σ τ) τ σ ∧
    v=u*explicitBallGamma d (actualBallFrequency d σ τ) τ σ ∧
      explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0 := by
  let s:=actualBallFrequency d σ τ
  let c:=((d:ℝ)-1)*σ
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hc:-1<c:=by
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    unfold c;linarith only [H]
  have hc':c<(d:ℝ)-1:=by
    have H:=mul_lt_mul_of_pos_left hσhi hm
    unfold c;simpa using H
  have hσ':0<1+((d:ℝ)-1)*σ:=by change 0<1+c;linarith
  obtain ⟨hs,hω⟩:=actual_ball_frequency_positive hτ (plate_actual_ball_rayleigh_positive hd hτ hσhi hσ')
  change 0<s at hs
  change s*(s+τ)=ω at hω
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω.symm
    (actual_ball_variational_affine_bound hd hτ.le hσhi hσ')).1
  have hN:=actual_first_ball_bessel_derivative_nonzero hd hs hτ hsD zero_lt_one hσhi hσ' hω
  let M:=actualRegularBesselFromSeries d s τ c 1 1 hs hτ hsD zero_lt_one zero_lt_one hN
  have ⟨hMJ,hMI,hγ⟩:=M.actual_moment_signs hs hτ hsD hc zero_lt_one zero_lt_one
  have hM0:u*M.MJ+v*M.MI=0:=hMoment
  obtain ⟨hu,_,hv⟩:=actual_degree_one_moment_normalization hMJ hMI hn hM0
  change v=u*M.γ at hv
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  have hFScaled:F=ᵐ[μ] (fun x=>u*actualRadialTrial M.extρ x i):=by
    filter_upwards [hF,ae_restrict_mem (actual_originBall_measurable d)] with x hx hxB
    have hR:actualRadius x≤1:=by
      have hh:actualRadius (x-0)<1:=hxB
      simpa using hh.le
    rw [hx]
    unfold actualRadialTrial explicitUnnormalizedRho
    rw [(M.actual_extended_inside hR).1,hv]
    change (u*M.J (actualRadius x)+u*M.γ*M.I (actualRadius x))*actualUnit x i=
      u*(M.ρ (actualRadius x)*actualUnit x i)
    unfold ActualRegularBesselMode.ρ
    ring
  have hBase:PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial M.extρ x i)
      (fun j x=>actualTrialGradient M.extρ M.extA x i j)
      (fun j k x=>actualTrialHessian M.extρ M.extA M.extP x i j k):=by
    simpa only [sub_zero] using M.actual_trial_weak_H2 hd hs hτ hsD hc hc' zero_lt_one zero_lt_one
      (actualOriginBall d) (actual_originBall_measurable d) (actual_originBall_bounded d) 0 i
  have hJets:=plate_ball_weakH2_jet_unique hH (plate_weakH2_const_mul u hBase) hFScaled
  have hE:(∫x,plateWeakEnergy σ τ G H x ∂μ)=
      u^2*(∫x,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i ∂μ):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [eventually_all.2 hJets.1,eventually_all.2 (fun j=>eventually_all.2 (hJets.2 j))] with x hg hh
    unfold plateWeakEnergy actualPlateTrialEnergy
    simp_rw [hg,hh,mul_pow,←Finset.mul_sum]
    ring
  have hMass:(∫x,F x^2 ∂μ)=u^2*(∫x,actualPlateTrialMass M.extρ x i ∂μ):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hFScaled] with x hx
    rw [hx,actualPlateTrialMass,mul_pow]
  change _=ω*(∫x,F x^2 ∂μ) at hFirst
  rw [hE,hMass] at hFirst
  have hFirstNorm:(∫x,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i ∂μ)=
      ω*(∫x,actualPlateTrialMass M.extρ x i ∂μ):=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [hFirst];ring
  have shear:=M.actual_ball_shear_from_coordinate_energy hd hs hτ hsD hc hc' zero_lt_one zero_lt_one rfl hω.symm i hFirstNorm
  refine ⟨hu,hγ,hv,?_⟩
  change τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)-(((d:ℝ)-1)-c)*M.q 1=0
  linarith only [shear]

#print axioms plate_actual_shear_from_regular_degree_one_minimizer
end
end ChasmanFreePlate
