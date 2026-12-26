import ChasmanActualBallInfimumPositivity
import ChasmanActualExplicitBallMode

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

/-- The actual normalized free-plate theorem, with full admissible
Poisson range and rigidity, relative to just the actual first-frequency
free-shear equality for the explicit regular degree-one mode. Positivity
of the true weak-H² ball infimum is now proved from the arbitrary
distributional L² Poincaré inequality, rather than assumed. -/
theorem actual_free_plate_core_single_spectral_input
    (d:ℕ) (hd:2≤d) {σ τ:ℝ}
    (hτ:0<τ) (hσlo:-1/((d:ℝ)-1)<σ) (hσhi:σ<1)
    (hShear:explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0)
    (Ω:Set (Fin d→ℝ)) (hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω) (hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualOriginBall d)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualOriginBall d) σ τ ∧
    (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualOriginBall d) σ τ→∃ y,Ω=actualCenteredUnitBall y):=by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  exact actual_free_plate_explicit_core d hd hτ hσlo hσhi
    (plate_actual_ball_rayleigh_positive hd hτ hσhi hσ') hShear Ω hΩ hbounded hnonempty hVol

#print axioms actual_free_plate_core_single_spectral_input
end
end ChasmanFreePlate
