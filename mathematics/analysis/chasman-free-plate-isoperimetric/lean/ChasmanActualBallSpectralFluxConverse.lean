import ChasmanActualEqualVolumeCore

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 2500000

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- Exact boundary flux, with NO assumed free-shear equality. -/
theorem actual_ball_radial_flux_boundary (hd:2≤d){ω:ℝ}(hω:ω=s*(s+τ)):
    (∫ r in (0:ℝ)..1,r^(d-1)*M.ballContinuousDensity ω r)=M.ballFlux 1 := by
  have D:∀ r∈Ioo (0:ℝ) 1,HasDerivAt M.ballFlux (r^(d-1)*M.ballContinuousDensity ω r) r:=
    fun r hr=>M.actual_ball_flux_derivative hd ⟨hr.1,hr.2.le⟩ hω
  have hI:IntervalIntegrable (fun r:ℝ=>r^(d-1)*M.ballContinuousDensity ω r) volume 0 1:=
    (continuousOn_id.pow _ |>.mul (M.actual_ball_quadratic_density_continuous ω)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one M.actual_ball_flux_continuous D hI]
  have hzero:M.ballFlux 0=0:=by
    unfold ballFlux
    simp [zero_pow (show d-1≠0 by omega),zero_pow (show d≠0 by omega)]
  rw [hzero,sub_zero]

/-- Exact combined physical energy-minus-mass boundary term on the
literal Lebesgue ball, also before any free-shear equation is used. -/
theorem actual_ball_combined_form_boundary (hd:2≤d)
    {σ ω:ℝ}(hσ:c=((d:ℝ)-1)*σ)(hω:ω=s*(s+τ)):
    (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x)=
      ((d:ℝ)*actualBallVolume d)*M.ballFlux 1 := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let f:ℝ→ℝ:=fun r=>M.ballContinuousDensity ω (max 0 (min 1 r))
  have hf:Continuous f:=(M.actual_ball_quadratic_density_continuous ω).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun r=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have hEq:(fun x=>trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x)
      =ᵐ[volume.restrict (actualOriginBall d)] (fun x=>f (actualRadius x)):=by
    filter_upwards [ae_restrict_mem (actual_originBall_measurable d),actual_pos_radius_ae
      (volume.restrict (actualOriginBall d)) (0:Fin d→ℝ)] with x hx hr
    have h1:actualRadius (x-0)<1:=hx
    rw [sub_zero] at hr h1
    rw [M.actual_physical_density_eq hσ x hr,M.actual_ball_continuous_density_eq ⟨hr,h1.le⟩]
    simp [f,min_eq_right h1.le,max_eq_right hr.le]
  rw [integral_congr_ae hEq,actual_radial_ball_integral (by omega : 0<d) f hf.measurable]
  have hEq' : (∫ r in Ioc (0:ℝ) 1,actualRadialDensity d r*f r)=
      ∫ r in Ioc (0:ℝ) 1,((d:ℝ)*actualBallVolume d)*(r^(d-1)*M.ballContinuousDensity ω r):=by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    unfold actualRadialDensity f
    simp only [min_eq_right hr.2,max_eq_right hr.1.le]
    ring
  rw [hEq',← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    M.actual_ball_radial_flux_boundary hd hω]

/-- The explicit positive normalized Bessel mixture's normal moment
is built into M. If any coordinate of this mixture attains exactly
the spectral energy, the free shear follows from the true radial
Green flux and positive boundary amplitude, rather than being assumed. -/
theorem actual_ball_shear_from_coordinate_energy (hd:2≤d)
    (hs:0<s)(hτ:0<τ)(hsD:s<(d:ℝ)+2)(hc:-1<c)(hc':c<(d:ℝ)-1)
    (hCJ:0<CJ)(hCI:0<CI)
    {σ ω:ℝ}(hσ:c=((d:ℝ)-1)*σ)(hω:ω=s*(s+τ))
    (i:Fin d)
    (hFirst:(∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i)=
      ω*(∫x in actualOriginBall d,actualPlateTrialMass M.extρ x i)):
    τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1 := by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  have hE(j:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-0) j) μ:=
    (M.actual_form_integrable_on_bounded_lebesgue hd (actualOriginBall d) (actual_originBall_measurable d)
      (actual_originBall_bounded d) 0 σ τ j).1
  have hM(j:Fin d):Integrable (fun x=>actualPlateTrialMass M.extρ (x-0) j) μ:=
    (M.actual_form_integrable_on_bounded_lebesgue hd (actualOriginBall d) (actual_originBall_measurable d)
      (actual_originBall_bounded d) 0 σ τ j).2
  have hS:=(actual_integrated_plate_combined μ σ τ ω M.extρ M.extA M.extP 0 hE hM).2
  simp only [sub_zero] at hS
  change (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x)=
    ∑ j:Fin d,((∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x j)-
      ω*(∫ x in actualOriginBall d,actualPlateTrialMass M.extρ x j)) at hS
  rw [M.actual_ball_combined_form_boundary hd hσ hω] at hS
  simp_rw [actual_ball_coordinate_energy_symmetry σ τ M.extρ M.extA M.extP _ i,
    actual_ball_coordinate_mass_symmetry M.extρ _ i,hFirst,sub_self,Finset.sum_const_zero] at hS
  have hC:0<(d:ℝ)*actualBallVolume d:=mul_pos (by exact_mod_cast (show 0<d by omega)) (actual_ball_volume_positive d)
  have hFlux:M.ballFlux 1=0:=(mul_eq_zero.mp hS).resolve_left hC.ne'
  have hbd:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  have hL:M.ballLaplace 1=(c-((d:ℝ)-1))*M.q 1:=by
    have H:=M.actual_profile_ODE (r:=1) (by norm_num)
    rw [hbd.2.2.2.2] at H
    rw [M.actual_ball_laplace]
    linarith only [H]
  have hrho:M.ρ 1=M.A 1+M.q 1:=hbd.2.2.2.1.trans hbd.2.2.1
  have hrhoPos:0<M.ρ 1:=by rw [hrho];exact add_pos hbd.1 hbd.2.1
  have hF:M.ballFlux 1=M.ρ 1*(τ*M.A 1-M.ballLaplaceD 1-(((d:ℝ)-1)-c)*M.q 1):=by
    unfold ballFlux
    simp only [one_pow,one_mul,mul_one]
    rw [hL,hrho]
    ring
  rw [hF] at hFlux
  have H:τ*M.A 1-M.ballLaplaceD 1-(((d:ℝ)-1)-c)*M.q 1=0:=(mul_eq_zero.mp hFlux).resolve_left hrhoPos.ne'
  unfold ballLaplaceD at H
  linarith only [H]

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_ball_combined_form_boundary
#print axioms ActualRegularBesselMode.actual_ball_shear_from_coordinate_energy
end
end ChasmanFreePlate
