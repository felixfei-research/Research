import ChasmanActualBallPermutation
import ChasmanActualBallEigenFlux

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 2500000
namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- The radial Green flux vanishes in the actual Lebesgue ball form:
literal coordinate energy-minus-mass integrates to zero. -/
theorem actual_ball_combined_form_zero
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω:ℝ} (hσ:c=((d:ℝ)-1)*σ)
    (hω:ω=s*(s+τ))
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1):
    (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x)=0:=by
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
    M.actual_ball_radial_eigen_identity hd hs hτ hsD hc hc' hCJ hCI hω hShear,mul_zero]

/-- The true coordinate trial eigenform energy/mass equality follows
from the regular actual Bessel ODE, the free moment and shear. It is no
longer an external input to the Rayleigh comparison. -/
theorem actual_ball_coordinate_eigen_identity
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω:ℝ} (hσ:c=((d:ℝ)-1)*σ)
    (hω:ω=s*(s+τ))
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (i:Fin d):
    (∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x i)=
      ω*(∫ x in actualOriginBall d,actualPlateTrialMass M.extρ x i):=by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  have hE(j:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-0) j) μ:=
    (M.actual_form_integrable_on_bounded_lebesgue hd (actualOriginBall d) (actual_originBall_measurable d)
      (actual_originBall_bounded d) 0 σ τ j).1
  have hM(j:Fin d):Integrable (fun x=>actualPlateTrialMass M.extρ (x-0) j) μ:=
    (M.actual_form_integrable_on_bounded_lebesgue hd (actualOriginBall d) (actual_originBall_measurable d)
      (actual_originBall_bounded d) 0 σ τ j).2
  have hS := (actual_integrated_plate_combined μ σ τ ω M.extρ M.extA M.extP 0 hE hM).2
  simp only [sub_zero] at hS
  change (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω M.extρ M.extA M.extP x)=
    ∑ j:Fin d,((∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ M.extρ M.extA M.extP x j)-
      ω*(∫ x in actualOriginBall d,actualPlateTrialMass M.extρ x j)) at hS
  rw [M.actual_ball_combined_form_zero hd hs hτ hsD hc hc' hCJ hCI hσ hω hShear] at hS
  simp_rw [actual_ball_coordinate_energy_symmetry σ τ M.extρ M.extA M.extP _ i,
    actual_ball_coordinate_mass_symmetry M.extρ _ i] at hS
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hS
  have hd':(d:ℝ)≠0:=by exact_mod_cast (show d≠0 by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hS.symm).resolve_left hd')

/-- The actual H² Rayleigh comparison with the actual ball Rayleigh
infimum itself. Both affine frequency bound and ball coordinate
quotient identity are now derived on Lebesgue space, not premises.

Remaining classical spectral inputs are the existence/identification of
the actual first positive ball minimizer with the regular degree-one
Bessel data M, factorization ω=s(s+τ), and its free shear equation. No
claim to have independently constructed the entire classical spectral
decomposition, proved the regular ODE provider, or established its
normal/shear boundary conditions from a weak eigenfunction. -/
theorem actual_free_plate_rayleigh_ball_relative
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hCJ:0<CJ) (hCI:0<CI)
    {σ ω:ℝ}
    (hσ:c=((d:ℝ)-1)*σ) (hσlo: -1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hω:ω=s*(s+τ))
    (hBall:ω=plateFirstRayleigh (actualOriginBall d) σ τ)
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualOriginBall d)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualOriginBall d) σ τ ∧
    (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualOriginBall d) σ τ→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial M.extρ (x-y) i)=0 := by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hclo:-1<c:=by
    rw [hσ]
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  have hchi:c<(d:ℝ)-1:=by
    rw [hσ]
    nlinarith [mul_lt_mul_of_pos_left hσhi hm]
  have hpos:0<1+((d:ℝ)-1)*σ:=by
    rw [← hσ]
    linarith
  have hAff':ω≤τ*((d:ℝ)+2):=by
    rw [hBall]
    exact actual_ball_variational_affine_bound hd hτ.le hσhi hpos
  have hAff:ω≤actualAffineBallRayleigh d τ 1:=by
    rw [actual_affine_ball_rayleigh_value hd zero_lt_one]
    exact hAff'
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω hAff').1
  rw [← hBall]
  exact M.actual_free_plate_rayleigh_infimum_relative hd hs hτ hCJ hCI zero_lt_one hσ hσlo hσhi hω hAff hShear
    Ω hΩ hbounded hnonempty hVol
    (M.actual_ball_coordinate_eigen_identity hd hs hτ hsD hclo hchi hCJ hCI hσ hω hShear)

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_ball_combined_form_zero
#print axioms ActualRegularBesselMode.actual_ball_coordinate_eigen_identity
#print axioms ActualRegularBesselMode.actual_free_plate_rayleigh_ball_relative
end
end ChasmanFreePlate
