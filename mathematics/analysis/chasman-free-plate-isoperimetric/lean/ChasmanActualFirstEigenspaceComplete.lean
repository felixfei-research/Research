import ChasmanActualFirstEigenspaceLinear

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

/-- Each common degree-one coordinate actually belongs to the first
positive weak eigenspace. Its form domain, positive mass, mean zero,
and exact energy and eigenform equations are all derived. -/
theorem plate_actual_each_common_coordinate_first {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)(i:Fin d):
    ∃T:PlateActualFirstWeakMember d σ τ,T.F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i) ∧
      0<plateBallMass T.F:=by
  let s:=actualBallFrequency d σ τ
  let c:=((d:ℝ)-1)*σ
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hc:-1<c:=by
    have E:=(div_lt_iff₀ hm).mp hσlo
    unfold c
    linarith only [E,mul_comm σ ((d:ℝ)-1)]
  have hc':c<(d:ℝ)-1:=by
    have E:=mul_lt_mul_of_pos_left hσhi hm
    unfold c
    simpa using E
  have hσ':0<1+((d:ℝ)-1)*σ:=by change 0<1+c;linarith
  obtain ⟨hs,hω⟩:=actual_ball_frequency_positive hτ (plate_actual_ball_rayleigh_positive hd hτ hσhi hσ')
  change 0<s at hs
  change s*(s+τ)=ω at hω
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω.symm
    (actual_ball_variational_affine_bound hd hτ.le hσhi hσ')).1
  have hN:=actual_first_ball_bessel_derivative_nonzero hd hs hτ hsD zero_lt_one hσhi hσ' hω
  let M:=actualRegularBesselFromSeries d s τ c 1 1 hs hτ hsD zero_lt_one zero_lt_one hN
  have hS:=plate_actual_ball_shear_unconditional hd hτ hσlo hσhi
  have hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1:=by
    change τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)-(((d:ℝ)-1)-c)*M.q 1=0 at hS
    linarith only [hS]
  let F(j:Fin d)(x:Fin d→ℝ):ℝ:=actualRadialTrial M.extρ x j
  let G(j k:Fin d)(x:Fin d→ℝ):ℝ:=actualTrialGradient M.extρ M.extA x j k
  let H(j k l:Fin d)(x:Fin d→ℝ):ℝ:=actualTrialHessian M.extρ M.extA M.extP x j k l
  have hW(j:Fin d):PlateWeakH2 (actualOriginBall d) (F j) (G j) (H j):=by
    simpa only [sub_zero] using M.actual_trial_weak_H2 hd hs hτ hsD hc hc' zero_lt_one zero_lt_one
      (actualOriginBall d) (actual_originBall_measurable d) (actual_originBall_bounded d) 0 j
  have hM(j:Fin d):(∫x in actualOriginBall d,F j x)=0:=plate_ball_radial_coordinate_mean_zero M.extρ j
  have hEnergy(j:Fin d):(∫x in actualOriginBall d,plateWeakEnergy σ τ (G j) (H j) x)=
    ω*(∫x in actualOriginBall d,(F j x)^2):=
    M.actual_ball_coordinate_eigen_identity hd hs hτ hsD hc hc' zero_lt_one zero_lt_one rfl hω.symm hShear j
  have hRep(j:Fin d):F j=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>actualRadialTrial (explicitBallRho d s τ σ) x j):=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d)] with x hx
    have hr:actualRadius x≤1:=by
      have Hx:actualRadius (x-0)<1:=hx
      simpa using Hx.le
    unfold F actualRadialTrial
    rw [(M.actual_extended_inside hr).1]
    rfl
  obtain ⟨f,g,h,j,u,v,hW0,hM0,hMass0,hE0,hn,hF0⟩:=plate_actual_first_regular_bessel_member hd hτ hσhi hσ'
  have hMom:=plate_actual_normal_moment_from_regular_degree_one_minimizer d hd hτ hσlo hσhi f g h hW0 hE0 j u v hF0
  obtain ⟨hu,_,hv,_⟩:=plate_actual_shear_from_regular_degree_one_minimizer d hd hτ hσlo hσhi f g h hW0 hE0 j u v hn hF0 hMom
  have hFScaled:f=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>u*F j x):=by
    filter_upwards [hF0,hRep j] with x hx hy
    rw [hx,hy]
    unfold actualRadialTrial explicitUnnormalizedRho explicitBallRho
    rw [hv]
    ring
  have E:plateBallMass f=u^2*plateBallMass (F j):=by
    unfold plateBallMass
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hFScaled] with x hx
    rw [hx,mul_pow]
  have hPosj:0<plateBallMass (F j):=by
    rw [E] at hMass0
    exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hu)).mp hMass0
  have hPosi:0<plateBallMass (F i):=by
    change 0<(∫x in actualOriginBall d,actualPlateTrialMass M.extρ x i)
    rw [actual_ball_coordinate_mass_symmetry M.extρ i j]
    exact hPosj
  let T:PlateActualFirstWeakMember d σ τ:=⟨F i,G i,H i,hW i,hM i,
    plate_actual_weak_first_eigen_of_energy hτ.le hσhi hσ' (hW i) (hM i) hPosi (hEnergy i)⟩
  exact ⟨T,hRep i,hPosi⟩

/-- Exact equality of the entire physical first weak eigenspace and
the linear span of the common regular degree-one coordinate profiles,
with arbitrary real coefficients including zero, in the AE sense
appropriate to H². Both inclusions are actually proved. -/
theorem plate_actual_entire_first_eigenspace_iff {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (F:(Fin d→ℝ)→ℝ):
    (∃T:PlateActualFirstWeakMember d σ τ,F=ᵐ[volume.restrict (actualOriginBall d)] T.F) ↔
    (∃c:Fin d→ℝ,F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>∑i,c i*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i)):=by
  constructor
  · rintro ⟨T,hF⟩
    obtain ⟨c,hC⟩:=plate_actual_entire_first_common_profile hd hτ hσlo hσhi T.weak T.mean
      (plate_weak_first_eigen_energy T.weak T.mean T.eigen)
    exact ⟨c,hF.trans hC⟩
  · rintro ⟨c,hC⟩
    choose S hS hPos using fun i:Fin d=>plate_actual_each_common_coordinate_first hd hτ hσlo hσhi i
    obtain ⟨T,hT⟩:=plate_actual_first_finite_span hd Finset.univ S c
    have hAll:∀ᵐx∂volume.restrict (actualOriginBall d),∀i:Fin d,
      (S i).F x=actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i:=by
      rw [ae_all_iff];exact hS
    refine ⟨T,?_⟩
    filter_upwards [hC,hAll] with x hx hA
    rw [hx,hT]
    apply Finset.sum_congr rfl
    intro i _
    rw [hA i]

#print axioms plate_actual_each_common_coordinate_first
#print axioms plate_actual_entire_first_eigenspace_iff
end
end ChasmanFreePlate
