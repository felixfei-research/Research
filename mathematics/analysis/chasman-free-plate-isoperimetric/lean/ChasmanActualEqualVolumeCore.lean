import ChasmanActualTranslationRayleigh

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1800000

def plateEqualVolumeRadius {d:ℕ}(Ω:Set (Fin d→ℝ)):ℝ:=
  ((volume Ω).toReal/actualBallVolume d)^(1/(d:ℝ))

/-- The positive same-volume radius is actually constructed from the
underlying real Lebesgue volume on every nonempty bounded open domain.
No supplied normalization radius or volume relation remains. -/
theorem plate_equal_volume_radius {d:ℕ}(hd:2≤d)
    (Ω:Set (Fin d→ℝ))(hΩ:IsOpen Ω)(hbounded:Bornology.IsBounded Ω)(hne:Ω.Nonempty):
    0<plateEqualVolumeRadius Ω ∧
      volume (actualRadiusBall d (plateEqualVolumeRadius Ω))=volume Ω := by
  let V:ℝ:=actualBallVolume d
  let W:ℝ:=(volume Ω).toReal
  let a:=plateEqualVolumeRadius Ω
  have hV:0<V:=actual_ball_volume_positive d
  have hW:0<W:=ENNReal.toReal_pos (hΩ.measure_pos volume hne).ne' hbounded.measure_lt_top.ne
  have hR:0<W/V:=div_pos hW hV
  have ha:0<a:=Real.rpow_pos_of_pos hR _
  refine ⟨ha,?_⟩
  have hd0:(d:ℝ)≠0:=by exact_mod_cast (show d≠0 by omega)
  have hPow:a^d=W/V:=by
    change ((W/V)^(1/(d:ℝ)))^d=W/V
    rw [←Real.rpow_natCast,←Real.rpow_mul hR.le,one_div,inv_mul_cancel₀ hd0,Real.rpow_one]
  have hVol:=plate_dilation_volume ha (actual_radiusBall_measurable d a)
  rw [plate_scaled_ball ha] at hVol
  have hReal:=congrArg ENNReal.toReal hVol
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _))] at hReal
  let B:ℝ:=(volume (actualRadiusBall d a)).toReal
  change V=(a^d)⁻¹*B at hReal
  have hA:0<a^d:=pow_pos ha _
  have hB:V*a^d=B:=by
    calc
      _=(a^d)⁻¹*B*a^d:=by rw [←hReal]
      _=B:=by rw [mul_comm ((a^d)⁻¹*B),←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  rw [hPow] at hB
  have hBW:B=W:=by
    rw [←mul_div_assoc,mul_comm V W,mul_div_cancel_right₀ _ hV.ne'] at hB
    exact hB.symm
  exact (ENNReal.toReal_eq_toReal_iff' (actual_radiusBall_measure_finite _ _) hbounded.measure_lt_top.ne).1 hBW

/-- The full same-volume physical-radius comparison and iff rigidity
for every nonempty bounded regular-open domain in all admissible
parameters, relative to just the first-ball explicit free-shear
condition at the actual correctly rescaled tension. The matching
radius, normalization, positive infimum and both equality directions
are now proved within Lean. -/
theorem actual_free_plate_equal_volume_single_spectral_input
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty)
    (hShear:let a:=plateEqualVolumeRadius Ω
      explicitBallShearResidual d (actualBallFrequency d σ (a^2*τ)) (a^2*τ) σ=0):
    let a:=plateEqualVolumeRadius Ω
    0<a ∧ volume (actualRadiusBall d a)=volume Ω ∧
    0<plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ ↔
        ∃y,Ω=actualCenteredRadiusBall a y):=by
  have hOpen:IsOpen Ω:=by rw [hΩ];exact isOpen_interior
  obtain ⟨ha,hVol⟩:=plate_equal_volume_radius hd Ω hOpen hbounded hnonempty
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have H: -1<σ*((d:ℝ)-1):=(div_lt_iff₀ hm).mp hσlo
    linarith only [H]
  exact ⟨ha,hVol,plate_actual_radius_ball_rayleigh_positive hd ha hτ hσhi hσ',
    actual_free_plate_radius_iff_single_spectral_input d hd ha hτ hσlo hσhi hShear
      Ω hΩ hbounded hnonempty hVol.symm⟩

#print axioms plate_equal_volume_radius
#print axioms actual_free_plate_equal_volume_single_spectral_input
end
end ChasmanFreePlate
