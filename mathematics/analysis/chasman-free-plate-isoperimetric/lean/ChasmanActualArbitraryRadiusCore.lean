import ChasmanActualDilationRayleigh

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def actualCenteredRadiusBall {d:ℕ}(a:ℝ)(y:Fin d→ℝ):Set (Fin d→ℝ):=
  {x|actualRadius (x-y)<a}

lemma plate_dilation_centered_rigidity {d:ℕ}{a:ℝ}(ha:0<a)
    {Ω:Set (Fin d→ℝ)}{y:Fin d→ℝ}
    (h:plateScaledDomain a Ω=actualCenteredUnitBall y):
    Ω=actualCenteredRadiusBall a (a•y):=by
  ext x
  have hMem:(a⁻¹•x∈plateScaledDomain a Ω)↔x∈Ω:=by
    change a•(a⁻¹•x)∈Ω ↔ x∈Ω
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [h] at hMem
  rw [←hMem]
  change actualRadius (a⁻¹•x-y)<1 ↔ actualRadius (x-a•y)<a
  have E:a•(a⁻¹•x-y)=x-a•y:=by rw [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [←E,actual_radius_scalar,abs_of_pos ha]
  constructor
  · intro h';simpa using (mul_lt_mul_left ha).2 h'
  · intro h';exact (mul_lt_mul_left ha).1 (by simpa using h')

/-- Positivity of the actual physically scaled ball infimum at every
positive radius, with the original tension parameter. -/
theorem plate_actual_radius_ball_rayleigh_positive {d:ℕ}(hd:2≤d)
    {a σ τ:ℝ}(ha:0<a)(hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    0<plateFirstRayleigh (actualRadiusBall d a) σ τ := by
  have H:=plate_firstRayleigh_dilation ha (actual_radiusBall_measurable d a) hτ.le hσ hσ'
  rw [plate_scaled_ball ha] at H
  have hpos:=plate_actual_ball_rayleigh_positive hd (mul_pos (pow_pos ha 2) hτ) hσ hσ'
  rw [H] at hpos
  exact (mul_pos_iff_of_pos_left (pow_pos ha 4)).1 hpos

/-- Actual weak-H² comparison and rigidity for arbitrary physical ball
radius. The ONLY remaining spectral premise is the literal explicit
unit-ball free-shear equality at the actual first frequency for the
correctly rescaled tension a² τ. All change-of-variables, derivative,
energy, mean and mass laws are derived from literal Lebesgue measures
and weak graphs. -/
theorem actual_free_plate_arbitrary_radius_single_spectral_input
    (d:ℕ)(hd:2≤d){a σ τ:ℝ}(ha:0<a)
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (hShear:explicitBallShearResidual d (actualBallFrequency d σ (a^2*τ)) (a^2*τ) σ=0)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty)
    (hVol:volume Ω=volume (actualRadiusBall d a)):
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ→
        ∃y,Ω=actualCenteredRadiusBall a y):=by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  have hΩmeas:MeasurableSet Ω:=(show IsOpen Ω from by rw [hΩ];exact isOpen_interior).measurableSet
  let U:=plateScaledDomain a Ω
  have hU:U=interior (closure U):=plate_scaledDomain_regular ha hΩ
  have hUb:Bornology.IsBounded U:=plate_scaledDomain_bounded ha hbounded
  have hUn:U.Nonempty:=plate_scaledDomain_nonempty ha hnonempty
  have hUV:volume U=volume (actualOriginBall d):=by
    change volume (plateScaledDomain a Ω)=_
    rw [plate_dilation_volume ha hΩmeas,hVol,←plate_dilation_volume ha (actual_radiusBall_measurable d a),plate_scaled_ball ha]
  have H:=actual_free_plate_core_single_spectral_input d hd (mul_pos (pow_pos ha _) hτ)
    hσlo hσhi hShear U hU hUb hUn hUV
  have hD:=plate_firstRayleigh_dilation ha hΩmeas hτ.le hσhi hσ'
  have hB:=plate_firstRayleigh_dilation ha (actual_radiusBall_measurable d a) hτ.le hσhi hσ'
  rw [plate_scaled_ball ha] at hB
  change plateFirstRayleigh U σ (a^2*τ)=_ at hD
  rw [hD,hB] at H
  refine ⟨le_of_mul_le_mul_left H.1 (pow_pos ha _),?_⟩
  intro hEq
  obtain ⟨y,hy⟩:=H.2 (by rw [hEq])
  exact ⟨a•y,plate_dilation_centered_rigidity ha hy⟩

#print axioms plate_actual_radius_ball_rayleigh_positive
#print axioms actual_free_plate_arbitrary_radius_single_spectral_input
end
end ChasmanFreePlate
