import ChasmanActualMixedNaturalBoundary

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

/-- Derivation of the classical natural normal moment from an actual
weak-H² variational minimizer with the unnormalized regular degree-one
Bessel representation. Every coefficient direction is an actual
admissible trial, and the arbitrary mixed Green flux is positive
semidefinite at the actual first frequency. Its minimizer has both
natural boundary conditions by the proved independent Wronskian.
There is no assumed boundary moment or shear. -/
theorem plate_actual_normal_moment_from_regular_degree_one_minimizer
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hFirst:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,F x^2))
    (i:Fin d)(u v:ℝ)
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>actualRadialTrial (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i)):
    u*explicitBesselNormalMoment d (-actualBallFrequency d σ τ) (((d:ℝ)-1)*σ)+
      v*explicitBesselNormalMoment d (actualBallFrequency d σ τ+τ) (((d:ℝ)-1)*σ)=0 := by
  let s:=actualBallFrequency d σ τ
  let c:=((d:ℝ)-1)*σ
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hc:-1<c:=by
    have H:-1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    unfold c;linarith only [H]
  have hσ':0<1+((d:ℝ)-1)*σ:=by change 0<1+c;linarith
  obtain ⟨hs,hω⟩:=actual_ball_frequency_positive hτ (plate_actual_ball_rayleigh_positive hd hτ hσhi hσ')
  change 0<s at hs
  change s*(s+τ)=ω at hω
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω.symm
    (actual_ball_variational_affine_bound hd hτ.le hσhi hσ')).1
  have hN:=actual_first_ball_bessel_derivative_nonzero hd hs hτ hsD zero_lt_one hσhi hσ' hω
  let M:=actualRegularBesselFromSeries d s τ c 1 1 hs hτ hsD zero_lt_one zero_lt_one hN
  have hPure(j:Fin d):
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.J x j)
        (fun k x=>actualTrialGradient M.J M.Jd x j k)
        (fun k l x=>actualTrialHessian M.J M.Jd M.Jdd x j k l) ∧
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.I x j)
        (fun k x=>actualTrialGradient M.I M.Id x j k)
        (fun k l x=>actualTrialHessian M.I M.Id M.Idd x j k l):=
    ⟨actual_mode_trial_weakH2 hd (show 0≤(d:ℝ)/2 by positivity) (-s) 1 j,
      actual_mode_trial_weakH2 hd (show 0≤(d:ℝ)/2 by positivity) (s+τ) 1 j⟩
  have hNonneg(U V:ℝ):0≤M.mixedFlux U V 1:=
    M.mixed_ball_flux_nonnegative hd rfl hτ.le hσhi hσ' hω.symm U V hPure
  have hZero:M.mixedFlux u v 1=0:=
    M.mixed_ball_flux_zero_of_actual_minimizer hd rfl hω.symm u v i F G H hH hF hFirst hPure
  have hNatural:=M.mixed_natural_boundary_from_minimal_flux hd hs hτ hsD zero_lt_one zero_lt_one u v hNonneg hZero
  rw [M.mixed_moment_linear] at hNatural
  exact hNatural.1

/-- Explicit remaining external STANDARD spectral facts for one
nonzero pure separated first mode. Unlike prior interfaces, this
package assumes neither natural normal moment, shear, nor degree-one
selection. Its final field is only the usual entire regular degree-one
ODE representation IF the degree is one. The radial Neumann lower
bound and polar angular gradient identity are standard separation
facts, not the new Chasman degree-one exclusion. Existence of this
spectral witness on the actual weak graph is still EXTERNAL. -/
structure PlateClassicalFirstSectorNoBoundary (d:ℕ)(σ τ:ℝ) where
  l:ℕ
  F:(Fin d→ℝ)→ℝ
  G:Fin d→(Fin d→ℝ)→ℝ
  H:Fin d→Fin d→(Fin d→ℝ)→ℝ
  weakGraph:PlateWeakH2 (actualOriginBall d) F G H
  meanZero:(∫x in actualOriginBall d,F x)=0
  massPositive:0<plateBallMass F
  firstEnergy:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
    plateFirstRayleigh (actualOriginBall d) σ τ*plateBallMass F
  radialGradient:l=0→∃ k:ℝ,0<k∧
    actualAlternating (actualBesselTerm ((d:ℝ)/2) (k^2))=0∧k^2*plateBallMass F≤plateBallGrad G
  angularGradient:2≤l→∃ (ν:Measure ℝ)(f:ℝ→ℝ)(R:ℝ),
    (∀ᵐ r∂ν,0<r∧r<1) ∧ (∀ᵐ r∂ν,0≤f r) ∧
    Integrable f ν ∧ Integrable (fun r=>f r/r^2) ν ∧
    plateBallMass F=(∫r,f r ∂ν) ∧ 0≤R ∧
    plateBallGrad G=R+((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*(∫r,f r/r^2 ∂ν)
  regularDegreeOne:l=1→∃ (i:Fin d)(u v:ℝ),(u≠0∨v≠0) ∧
    (F=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>actualRadialTrial (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i))

/-- No natural boundary condition is needed as a premise for the
spectral classification of every nonzero separated first witness.
The novel degree-one selection, common normalized profile, and
free-shear equality are derived in actual weak H². -/
theorem plate_classical_first_sector_no_boundary_classification
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (D:PlateClassicalFirstSectorNoBoundary d σ τ):
    D.l=1 ∧
      (∃ (i:Fin d)(u:ℝ),u≠0 ∧
        (D.F=ᵐ[volume.restrict (actualOriginBall d)]
          (fun x=>u*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i))) ∧
      explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0 := by
  have hl:=plate_actual_first_separated_degree_one d hd hτ hσlo hσhi D.l D.F D.G D.H
    D.weakGraph D.massPositive D.firstEnergy D.radialGradient D.angularGradient
  obtain ⟨i,u,v,hn,hF⟩:=D.regularDegreeOne hl
  have hM:=plate_actual_normal_moment_from_regular_degree_one_minimizer d hd hτ hσlo hσhi
    D.F D.G D.H D.weakGraph D.firstEnergy i u v hF
  obtain ⟨hu,hγ,hv,hS⟩:=plate_actual_shear_from_regular_degree_one_minimizer d hd hτ hσlo hσhi
    D.F D.G D.H D.weakGraph D.firstEnergy i u v hn hF hM
  refine ⟨hl,⟨i,u,hu,?_⟩,hS⟩
  filter_upwards [hF] with x hx
  rw [hx]
  unfold actualRadialTrial explicitUnnormalizedRho explicitBallRho
  rw [hv];ring

/-- Full actual same-volume physical free-plate comparison and iff
rigidity, with positive same-volume radius and positive ball infimum,
relative only to the explicitly named standard spectral existence,
polar gradient, and unnormalized regular ODE representation data.
No novel degree-one selection and NO free natural boundary equation
is assumed. The classical external spectral witness itself has not
been constructed here. -/
theorem actual_free_plate_equal_volume_relative_classical_sector_no_boundary
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty)
    (D:PlateClassicalFirstSectorNoBoundary d σ ((plateEqualVolumeRadius Ω)^2*τ)):
    let a:=plateEqualVolumeRadius Ω
    0<a ∧ volume (actualRadiusBall d a)=volume Ω ∧
    0<plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ ↔
        ∃y,Ω=actualCenteredRadiusBall a y):=by
  have hOpen:IsOpen Ω:=by rw [hΩ];exact isOpen_interior
  have ha:0<plateEqualVolumeRadius Ω:=(plate_equal_volume_radius hd Ω hOpen hbounded hnonempty).1
  have hS:explicitBallShearResidual d
      (actualBallFrequency d σ ((plateEqualVolumeRadius Ω)^2*τ))
      ((plateEqualVolumeRadius Ω)^2*τ) σ=0:=
    (plate_classical_first_sector_no_boundary_classification d hd (mul_pos (pow_pos ha 2) hτ) hσlo hσhi D).2.2
  exact actual_free_plate_equal_volume_single_spectral_input d hd hτ hσlo hσhi Ω hΩ hbounded hnonempty hS

#print axioms plate_actual_normal_moment_from_regular_degree_one_minimizer
#print axioms plate_classical_first_sector_no_boundary_classification
#print axioms actual_free_plate_equal_volume_relative_classical_sector_no_boundary
end
end ChasmanFreePlate
