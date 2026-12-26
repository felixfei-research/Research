import ChasmanActualNeumannRayleighBridge

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 2400000

/-- Positive root of the actual factorized ball variational frequency.
No frequency choice is left abstract. -/
def actualBallFrequency (d:ℕ) (σ τ:ℝ):ℝ:=
  (Real.sqrt (τ^2+4*plateFirstRayleigh (actualOriginBall d) σ τ)-τ)/2

theorem actual_ball_frequency_positive {d:ℕ} {σ τ:ℝ} (hτ:0<τ)
    (hpos:0<plateFirstRayleigh (actualOriginBall d) σ τ):
    0<actualBallFrequency d σ τ ∧
      actualBallFrequency d σ τ*(actualBallFrequency d σ τ+τ)=
        plateFirstRayleigh (actualOriginBall d) σ τ:=by
  have hrad:0≤τ^2+4*plateFirstRayleigh (actualOriginBall d) σ τ:=by positivity
  have hs:=Real.sq_sqrt hrad
  have hs0:=Real.sqrt_nonneg (τ^2+4*plateFirstRayleigh (actualOriginBall d) σ τ)
  unfold actualBallFrequency
  constructor
  · by_contra! H
    have hh:Real.sqrt (τ^2+4*plateFirstRayleigh (actualOriginBall d) σ τ)≤τ:=by linarith
    have hsq:=pow_le_pow_left₀ hs0 hh 2
    linarith only [hs,hsq,hpos]
  · nlinarith only [hs]

def explicitBesselNormalMoment (d:ℕ) (z c:ℝ):ℝ:=
  actualBesselModeDD ((d:ℝ)/2) z 1 1-
    c*radialQ (actualBesselMode ((d:ℝ)/2) z 1) (actualBesselModeD ((d:ℝ)/2) z 1) 1

def explicitBallGamma (d:ℕ) (s τ σ:ℝ):ℝ:=
  -(explicitBesselNormalMoment d (-s) (((d:ℝ)-1)*σ))/
    explicitBesselNormalMoment d (s+τ) (((d:ℝ)-1)*σ)

def explicitBallRho (d:ℕ) (s τ σ:ℝ) (r:ℝ):ℝ:=
  actualBesselMode ((d:ℝ)/2) (-s) 1 r+
    explicitBallGamma d s τ σ*actualBesselMode ((d:ℝ)/2) (s+τ) 1 r

def explicitBallA (d:ℕ) (s τ σ:ℝ) (r:ℝ):ℝ:=
  actualBesselModeD ((d:ℝ)/2) (-s) 1 r+
    explicitBallGamma d s τ σ*actualBesselModeD ((d:ℝ)/2) (s+τ) 1 r

/-- The one remaining scalar spectral condition at the actual ball
frequency: free shear for the completely explicit regular Bessel mixture.
No data structure supplies the Bessel series, q, P, amplitudes or
adjacent-order identities. -/
def explicitBallShearResidual (d:ℕ) (s τ σ:ℝ):ℝ:=
  τ*explicitBallA d s τ σ 1+
    (s*actualBesselModeD ((d:ℝ)/2) (-s) 1 1-
      (s+τ)*explicitBallGamma d s τ σ*actualBesselModeD ((d:ℝ)/2) (s+τ) 1 1)-
    (((d:ℝ)-1)-((d:ℝ)-1)*σ)*radialQ (explicitBallRho d s τ σ) (explicitBallA d s τ σ) 1

/-- The entire proof of the Chasman comparison on unit-radius
normalized Lebesgue regular-open domains, relative to precisely two
ball spectral inputs: positive actual Rayleigh infimum and the zero
free shear residual of the explicit regular degree-one mixture at
the actual positive algebraic frequency. Entire Bessel provider,
no-zero first-Neumann condition, affine bound, true weak-H² trial
admissibility, all derivative and density estimates, eigenform
equality and strict equality classification are derived. -/
theorem actual_free_plate_explicit_shear_relative
    (d:ℕ) (hd:2≤d) {σ τ:ℝ}
    (hτ:0<τ) (hσlo:-1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hpos:0<plateFirstRayleigh (actualOriginBall d) σ τ)
    (hShear:explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualOriginBall d)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualOriginBall d) σ τ ∧
    (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualOriginBall d) σ τ→∃ y,Ω=actualCenteredUnitBall y) ∧
      ∃ y:Fin d→ℝ,∀ i,(∫ x in Ω,actualRadialTrial
        (fun r=> if r≤1 then explicitBallRho d (actualBallFrequency d σ τ) τ σ r else
          let s:=actualBallFrequency d σ τ
          let c:=((d:ℝ)-1)*σ
          let A:=explicitBallA d s τ σ
          let q:=radialQ (explicitBallRho d s τ σ) A
          let B:=radialB (explicitBallRho d s τ σ)
          if 0≤c then posRho (B 1) (q 1) c r
          else negRho (A 1) (q 1) ((-c)*q 1/A 1) r) (x-y) i)=0 := by
  let s:=actualBallFrequency d σ τ
  let c:=((d:ℝ)-1)*σ
  obtain ⟨hs,hω⟩:=actual_ball_frequency_positive hτ hpos
  change 0<s at hs
  change s*(s+τ)=plateFirstRayleigh (actualOriginBall d) σ τ at hω
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  have hAff:plateFirstRayleigh (actualOriginBall d) σ τ≤τ*((d:ℝ)+2):=
    actual_ball_variational_affine_bound hd hτ.le hσhi hσ'
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hω.symm hAff).1
  have hN:=actual_first_ball_bessel_derivative_nonzero hd hs hτ hsD zero_lt_one hσhi hσ' hω
  let M:=actualRegularBesselFromSeries d s τ c 1 1 hs hτ hsD zero_lt_one zero_lt_one hN
  have hS:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1:=by
    change τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)-(((d:ℝ)-1)-c)*M.q 1=0 at hShear
    linarith only [hShear]
  exact M.actual_free_plate_rayleigh_ball_relative hd hs hτ zero_lt_one zero_lt_one rfl hσlo hσhi hω.symm rfl hS
    Ω hΩ hbounded hnonempty hVol

/-- Simpler main comparison interface, without exposing the auxiliary
centering trial in the conclusion. -/
theorem actual_free_plate_explicit_core
    (d:ℕ) (hd:2≤d) {σ τ:ℝ}
    (hτ:0<τ) (hσlo:-1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hpos:0<plateFirstRayleigh (actualOriginBall d) σ τ)
    (hShear:explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualOriginBall d)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualOriginBall d) σ τ ∧
    (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualOriginBall d) σ τ→∃ y,Ω=actualCenteredUnitBall y):=
  let H:=actual_free_plate_explicit_shear_relative d hd hτ hσlo hσhi hpos hShear Ω hΩ hbounded hnonempty hVol
  ⟨H.1,H.2.1⟩

#print axioms actual_ball_frequency_positive
#print axioms actual_free_plate_explicit_core
end
end ChasmanFreePlate
