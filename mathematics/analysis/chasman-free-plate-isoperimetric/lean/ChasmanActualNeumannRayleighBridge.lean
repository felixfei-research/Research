import ChasmanActualEntireModeWeakH2

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 3200000

def neumannMode (d:ℕ) (k C:ℝ):ℝ→ℝ:=actualBesselMode ((d:ℝ)/2) (-k) C
def neumannModeD (d:ℕ) (k C:ℝ):ℝ→ℝ:=actualBesselModeD ((d:ℝ)/2) (-k) C
def neumannModeDD (d:ℕ) (k C:ℝ):ℝ→ℝ:=actualBesselModeDD ((d:ℝ)/2) (-k) C
def neumannModeQ (d:ℕ) (k C:ℝ):ℝ→ℝ:=radialQ (neumannMode d k C) (neumannModeD d k C)

def neumannDensity (d:ℕ) (k C σ τ r:ℝ):ℝ :=
  density ((d:ℝ)-1) (((d:ℝ)-1)*σ) τ (k*(k+τ))
    (neumannMode d k C r) (neumannModeD d k C r)
    (neumannModeD d k C r+r*neumannModeQ d k C r)
    (neumannModeQ d k C r) (neumannModeDD d k C r)

def neumannFlux (d:ℕ) (k C σ τ r:ℝ):ℝ :=
  τ*r^(d-1)*(neumannMode d k C r)*(neumannModeD d k C r)-
    (((d:ℝ)-1)-((d:ℝ)-1)*σ)*r^d*(neumannModeQ d k C r)^2

private lemma radial_weight_derivative {n:ℕ} (hn:0<n) {r:ℝ} (hr:0<r):
    HasDerivAt (fun t:ℝ=>t^n) ((n:ℝ)*r^n/r) r:=by
  convert (hasDerivAt_pow n r) using 1
  have H:n-1+1=n:=by omega
  have hp:r^n=r^(n-1)*r:=by rw [←pow_succ,H]
  rw [hp]
  field_simp [hr.ne']

private lemma neumann_rho_relation (d:ℕ) (k C:ℝ) {r:ℝ} (hr:r≠0):
    neumannMode d k C r=r*(neumannModeD d k C r+r*neumannModeQ d k C r):=by
  unfold neumannModeQ radialQ radialB
  field_simp [hr]
  <;> ring

private lemma neumann_mode_ODE (d:ℕ) (k C r:ℝ):
    neumannModeDD d k C r=((d:ℝ)-1)*neumannModeQ d k C r-k*neumannMode d k C r:=by
  unfold neumannModeDD neumannModeQ neumannMode neumannModeD
  rw [actual_mode_ODE_global (by positivity)]
  ring

/-- True radial Green identity for a pure degree-one regular Neumann
mode at an arbitrary positive frequency. No first-root information or
ball eigenfunction property is assumed. -/
theorem neumann_flux_derivative {d:ℕ} (hd:2≤d) (k C σ τ:ℝ) {r:ℝ} (hr:0<r):
    HasDerivAt (neumannFlux d k C σ τ) (r^(d-1)*neumannDensity d k C σ τ r) r:=by
  obtain ⟨DF,DA⟩:=actual_mode_derivatives (β:=(d:ℝ)/2) (by positivity) (-k) C r
  change HasDerivAt (neumannMode d k C) (neumannModeD d k C r) r at DF
  change HasDerivAt (neumannModeD d k C) (neumannModeDD d k C r) r at DA
  have Dq:HasDerivAt (neumannModeQ d k C)
      (-(neumannModeDD d k C r+2*neumannModeQ d k C r)/r) r:=
    actual_radial_Q_derivative hr DF DA
  have dm:0<d-1:=by omega
  have dd:0<d:=by omega
  have H:=(((radial_weight_derivative dm hr).mul DF).mul DA |>.const_mul τ).sub
    (((radial_weight_derivative dd hr).const_mul (((d:ℝ)-1)-((d:ℝ)-1)*σ)).mul (Dq.pow 2))
  convert H using 1
  · funext t
    unfold neumannFlux
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  · have hdm:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by simpa using Nat.cast_sub (R:=ℝ) (by omega : 1≤d)
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
    norm_num
    rw [hdm]
    have Hpow:r^d=r^(d-1)*r:=by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
    rw [Hpow,neumann_mode_ODE]
    unfold neumannDensity density reduced
    rw [neumann_mode_ODE,neumann_rho_relation d k C hr.ne']
    field_simp [hr.ne']
    <;> ring

theorem neumann_flux_continuous (d:ℕ) (k C σ τ:ℝ):Continuous (neumannFlux d k C σ τ):=by
  obtain ⟨hF,hA,hq,hP⟩:=actual_mode_profiles_continuous (β:=(d:ℝ)/2) (by positivity) (-k) C
  change Continuous (neumannMode d k C) at hF
  change Continuous (neumannModeD d k C) at hA
  change Continuous (neumannModeQ d k C) at hq
  unfold neumannFlux
  fun_prop

theorem neumann_density_continuous (d:ℕ) (k C σ τ:ℝ):Continuous (neumannDensity d k C σ τ):=by
  obtain ⟨hF,hA,hq,hP⟩:=actual_mode_profiles_continuous (β:=(d:ℝ)/2) (by positivity) (-k) C
  change Continuous (neumannMode d k C) at hF
  change Continuous (neumannModeD d k C) at hA
  change Continuous (neumannModeDD d k C) at hP
  change Continuous (neumannModeQ d k C) at hq
  unfold neumannDensity density reduced
  fun_prop

/-- A regular Neumann mode with vanishing radial derivative at 1
has strictly negative integrated plate-energy minus the expected
factorized frequency, using only σ<1 and the positive radial value. -/
theorem neumann_radial_energy_strict {d:ℕ} (hd:2≤d) {k C σ τ:ℝ}
    (hk:0<k) (hkD:k<(d:ℝ)+2) (hC:0<C) (hσ:σ<1)
    (hN:neumannModeD d k C 1=0):
    (∫ r in (0:ℝ)..1,r^(d-1)*neumannDensity d k C σ τ r)<0:=by
  have hD:∀ r∈Ioo (0:ℝ) 1,HasDerivAt (neumannFlux d k C σ τ)
      (r^(d-1)*neumannDensity d k C σ τ r) r:=fun r hr=>neumann_flux_derivative hd k C σ τ hr.1
  have hI:IntervalIntegrable (fun r=>r^(d-1)*neumannDensity d k C σ τ r) volume 0 1:=
    ((continuous_id.pow _).mul (neumann_density_continuous d k C σ τ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (neumann_flux_continuous d k C σ τ).continuousOn hD hI]
  have hzero:neumannFlux d k C σ τ 0=0:=by
    unfold neumannFlux
    simp [zero_pow (show d-1≠0 by omega),zero_pow (show d≠0 by omega)]
  have hq:neumannModeQ d k C 1=neumannMode d k C 1:=by
    unfold neumannModeQ radialQ radialB
    simp [hN]
  have hF:0<neumannMode d k C 1:=actual_mode_ordinary_pos (by positivity) hk (by linarith) hC
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<((d:ℝ)-1)-((d:ℝ)-1)*σ:=by
    have H:0<((d:ℝ)-1)*(1-σ):=mul_pos (by linarith) (sub_pos.mpr hσ)
    linarith
  rw [hzero,sub_zero]
  unfold neumannFlux
  simp only [one_pow,one_mul,mul_one,hN,mul_zero,zero_sub,hq]
  exact neg_lt_zero.mpr (mul_pos hm (sq_pos_of_pos hF))

theorem neumann_combined_ball_strict {d:ℕ} (hd:2≤d) {k C σ τ:ℝ}
    (hk:0<k) (hkD:k<(d:ℝ)+2) (hC:0<C) (hσ:σ<1)
    (hN:neumannModeD d k C 1=0):
    (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ (k*(k+τ))
      (neumannMode d k C) (neumannModeD d k C) (neumannModeDD d k C) x)<0:=by
  letI : Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  have hEq:(fun x=>trialCombinedPhysicalDensity σ τ (k*(k+τ))
      (neumannMode d k C) (neumannModeD d k C) (neumannModeDD d k C) x)
      =ᵐ[volume.restrict (actualOriginBall d)] (fun x=>neumannDensity d k C σ τ (actualRadius x)):=by
    filter_upwards [actual_pos_radius_ae (volume.restrict (actualOriginBall d)) (0:Fin d→ℝ)] with x hr
    rw [sub_zero] at hr
    rw [actual_trial_combined_density_eq σ τ (k*(k+τ)) _ _ _ x hr]
    unfold neumannDensity
    have E:neumannMode d k C (actualRadius x)/actualRadius x=
      neumannModeD d k C (actualRadius x)+actualRadius x*neumannModeQ d k C (actualRadius x):=by
      rw [neumann_rho_relation d k C hr.ne',mul_div_cancel_left₀ _ hr.ne']
    rw [E]
    rfl
  rw [integral_congr_ae hEq,actual_radial_ball_integral (by omega : 0<d) _
      (neumann_density_continuous d k C σ τ).measurable]
  have E:(fun r=>actualRadialDensity d r*neumannDensity d k C σ τ r)=
      fun r=>((d:ℝ)*actualBallVolume d)*(r^(d-1)*neumannDensity d k C σ τ r):=by
    funext r;unfold actualRadialDensity;ring
  rw [E,←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul]
  exact mul_neg_of_pos_of_neg (mul_pos (by exact_mod_cast (show 0<d by omega))
    (actual_ball_volume_positive d)) (neumann_radial_energy_strict hd hk hkD hC hσ hN)

private theorem actual_radial_trial_ball_mean_zero {d:ℕ} (ρ:ℝ→ℝ) (i:Fin d):
    (∫ x in actualOriginBall d,actualRadialTrial ρ x i)=0:=by
  have H:=actual_ball_integral_neg (fun x=>actualRadialTrial ρ x i)
  have E(x:Fin d→ℝ):actualRadialTrial ρ (-x) i= -actualRadialTrial ρ x i:=by
    unfold actualRadialTrial actualUnit
    rw [actual_radius_neg,Pi.neg_apply,neg_div,mul_neg]
  simp only [E,integral_neg] at H
  linarith only [H]

/-- Any regular positive degree-one Neumann derivative zero provides an
explicit genuine plate trial of strictly smaller quotient than
k(k+τ). This is the exact spectral exclusion bridge, not an input about
the first positive Neumann zero. -/
theorem neumann_ball_rayleigh_strict {d:ℕ} (hd:2≤d) {k C σ τ:ℝ}
    (hk:0<k) (hkD:k<(d:ℝ)+2) (hC:0<C) (hτ:0≤τ) (hσ:σ<1)
    (hσ':0<1+((d:ℝ)-1)*σ) (hN:neumannModeD d k C 1=0):
    plateFirstRayleigh (actualOriginBall d) σ τ<k*(k+τ):=by
  let ρ:=neumannMode d k C
  let A:=neumannModeD d k C
  let P:=neumannModeDD d k C
  let ω:=k*(k+τ)
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  let i:Fin d:=⟨0,by omega⟩
  have hE(j:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ ρ A P (x-0) j) μ:=by
    simpa [sub_zero,μ,ρ,A,P,neumannMode,neumannModeD,neumannModeDD] using
      (actual_mode_trial_energy_mass_integrable hd (β:=(d:ℝ)/2) (by positivity) (-k) C σ τ j).1
  have hM(j:Fin d):Integrable (fun x=>actualPlateTrialMass ρ (x-0) j) μ:=by
    simpa [sub_zero,μ,ρ,neumannMode] using
      (actual_mode_trial_energy_mass_integrable hd (β:=(d:ℝ)/2) (by positivity) (-k) C σ τ j).2
  have hS:=(actual_integrated_plate_combined μ σ τ ω ρ A P 0 hE hM).2
  simp only [sub_zero] at hS
  change (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω ρ A P x)=
    ∑ j:Fin d,((∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x j)-
      ω*(∫ x in actualOriginBall d,actualPlateTrialMass ρ x j)) at hS
  have Hneg:=neumann_combined_ball_strict (τ:=τ) hd hk hkD hC hσ hN
  change (∫ x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω ρ A P x)<0 at Hneg
  rw [hS] at Hneg
  simp_rw [actual_ball_coordinate_energy_symmetry σ τ ρ A P _ i,
    actual_ball_coordinate_mass_symmetry ρ _ i] at Hneg
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Hneg
  have hd':(0:ℝ)<d:=by exact_mod_cast (show 0<d by omega)
  have hneg:(∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x i)-
      ω*(∫ x in actualOriginBall d,actualPlateTrialMass ρ x i)<0:=
    by by_contra! hn; exact (not_lt_of_ge (mul_nonneg hd'.le hn)) Hneg
  have hmassnonneg:0<(∫ x in actualOriginBall d,actualPlateTrialMass ρ x i):=by
    by_contra! hb
    have hz:(∫ x in actualOriginBall d,actualPlateTrialMass ρ x i)=0:=
      le_antisymm hb (integral_nonneg (fun x=>sq_nonneg _))
    rw [hz,mul_zero,sub_zero] at hneg
    have H:0≤(∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x i):=
      integral_nonneg (plate_weak_energy_nonneg hτ hσ hσ'
        (fun j x=>actualTrialGradient ρ A x i j) (fun j k x=>actualTrialHessian ρ A P x i j k))
    linarith only [H,hneg]
  have hH:PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial ρ x i)
      (fun j x=>actualTrialGradient ρ A x i j) (fun j k x=>actualTrialHessian ρ A P x i j k):=
    actual_mode_trial_weakH2 hd (β:=(d:ℝ)/2) (by positivity) (-k) C i
  have hRay:=plate_first_rayleigh_lower (actualOriginBall d) hτ hσ hσ'
    _ _ _ hH (actual_radial_trial_ball_mean_zero ρ i)
  change plateFirstRayleigh (actualOriginBall d) σ τ*(∫ x in actualOriginBall d,actualPlateTrialMass ρ x i)≤
    ∫ x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x i at hRay
  exact (lt_of_mul_lt_mul_right (hRay.trans_lt (sub_neg.mp hneg)) hmassnonneg.le)

/-- The first-Neumann derivative nonzero condition now follows from
the actual plate variational minimum and explicit scaled trial, with
no separate spectral bound or asserted root theorem. -/
theorem actual_first_ball_bessel_derivative_nonzero {d:ℕ} (hd:2≤d) {s τ σ CJ:ℝ}
    (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2) (hCJ:0<CJ)
    (hσ:σ<1) (hσ':0<1+((d:ℝ)-1)*σ)
    (hBall:s*(s+τ)=plateFirstRayleigh (actualOriginBall d) σ τ):
    ∀ r∈Icc (0:ℝ) 1,actualBesselModeD ((d:ℝ)/2) (-s) CJ r≠0:=by
  intro r hr he
  by_cases hr0:r=0
  · subst r;rw [actual_mode_d_zero] at he;exact hCJ.ne' he
  have hrp:0<r:=lt_of_le_of_ne hr.1 (Ne.symm hr0)
  let k:=s*r^2
  have hk:0<k:=mul_pos hs (sq_pos_of_pos hrp)
  have hkS:k≤s:=mul_le_of_le_one_right hs.le (by nlinarith [hr.1,hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)])
  have hkD:k<(d:ℝ)+2:=hkS.trans_lt hsD
  have hN:neumannModeD d k CJ 1=0:=by
    unfold neumannModeD
    rw [actual_mode_d_series] at he ⊢
    simp only [one_pow,mul_one]
    rw [show -k=(-s)*r^2 by dsimp [k];ring]
    exact he
  have hlt:=neumann_ball_rayleigh_strict hd hk hkD hCJ hτ.le hσ hσ' hN
  have hle:k*(k+τ)≤s*(s+τ):=
    mul_le_mul hkS (add_le_add_right hkS τ) (by positivity : 0≤k+τ) hs.le
  rw [← hBall] at hlt
  exact (not_lt_of_ge hle) hlt

#print axioms neumann_flux_derivative
#print axioms neumann_ball_rayleigh_strict
#print axioms actual_first_ball_bessel_derivative_nonzero
end
end ChasmanFreePlate
