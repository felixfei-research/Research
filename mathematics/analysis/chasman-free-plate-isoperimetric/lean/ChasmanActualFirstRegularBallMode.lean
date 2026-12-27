import ChasmanActualSingularModeExclusion
import ChasmanActualClassicalSectorNoBoundary

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1500000

lemma plate_radial_ae_pullback {d:ℕ}(hd:0<d){f g:ℝ→ℝ}
    (h:f=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g):
    (fun x:Fin d→ℝ=>f (actualRadius x))=ᵐ[volume.restrict (actualOriginBall d)]
    (fun x=>g (actualRadius x)):=by
  have E:volume.restrict (Ioo (0:ℝ) 1)=volume.restrict (Ioc (0:ℝ) 1):=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [E] at h
  have HR:f=ᵐ[actualRadialBallMeasure d] g:=by
    unfold actualRadialBallMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  rw [←actual_radial_measure_pushforward hd] at HR
  exact ae_of_ae_map actual_radius_continuous.measurable.aemeasurable HR

/-- A physical L² factor with the single angular coordinate and true
weak Helmholtz equation is a constant multiple of the regular,
entire normalized Bessel mode in the physical ball itself. -/
theorem plate_actual_single_factor_regular_physical {d:ℕ}(hd:2≤d){z:ℝ}
    {U:(Fin d→ℝ)→ℝ}{ρ:ℝ→ℝ}(i:Fin d)
    (hU:MemLp U 2 (volume.restrict (actualOriginBall d)))(hρ:Measurable ρ)
    (hP:U=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>ρ (actualRadius x)*(x i/actualRadius x)))
    (hPDE:∀T:PlateCompactTest d,plateBallPair U T.laplace.f=z*plateBallPair U T.f)
    (hPos:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d z r):
    ∃C:ℝ,U=ᵐ[volume.restrict (actualOriginBall d)]
      (fun x=>C*actualRadialTrial (plateActualGroundMode d z) x i):=by
  have hd0:0<d:=by omega
  have hMass:Integrable (fun r=>ρ r^2) (actualRadialBallMeasure d):=
    (plate_actual_single_coordinate_radial_mass hd0 i hU hρ hP).1
  have hEq:=plate_actual_radial_weighted_equation hd0
    (fun h hh hS=>plate_actual_factor_annular_distribution hd0 i hU hρ hP hPDE hh hS)
  obtain ⟨C,hR⟩:=plate_actual_radial_factor_regular hd hρ hMass hPos hEq
  have hX:=plate_radial_ae_pullback hd0 hR
  refine ⟨C,?_⟩
  filter_upwards [hP,hX] with x hx hR
  change U x=C*actualRadialTrial (plateActualGroundMode d z) x i
  change ρ (actualRadius x)=C*plateActualGroundMode d z (actualRadius x) at hR
  rw [hx,hR]
  unfold actualRadialTrial actualUnit
  ring

/-- The genuine first minimizer on the actual weak H² graph is now
constructed in the regular degree-one Bessel class, with the exact
first frequency and nonzero coefficients, not supplied abstractly. -/
theorem plate_actual_first_regular_bessel_member {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    ∃(F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
      (i:Fin d)(u v:ℝ),PlateWeakH2 (actualOriginBall d) F G H ∧
      (∫x in actualOriginBall d,F x)=0∧
      0<plateBallMass F ∧
      (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
        plateFirstRayleigh (actualOriginBall d) σ τ*plateBallMass F ∧
      (u≠0∨v≠0)∧
      F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>actualRadialTrial
        (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i):=by
  let s:=actualBallFrequency d σ τ
  let b:=s+τ
  have hω:=plate_actual_ball_rayleigh_positive hd hτ hσ hσ'
  obtain ⟨hs,hProd⟩:=actual_ball_frequency_positive hτ hω
  change 0<s at hs
  change s*b=plateFirstRayleigh (actualOriginBall d) σ τ at hProd
  have hsD:s<(d:ℝ)+2:=(actual_ball_parameter_budget hd hτ hs hProd.symm
    (actual_ball_variational_affine_bound hd hτ.le hσ hσ')).1
  have hb:0<b:=by dsimp [b];linarith
  have HP:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d (-s) r:=
    fun r hr hr' =>plate_actual_helmholtz_mode_positive hs hsD hr hr'
  have HQ:∀r:ℝ,0 < r → r ≤ 1 → 0 < plateActualGroundMode d b r:=
    fun r hr _=>plate_actual_modified_mode_positive hb.le hr
  obtain ⟨F,G,H,i,ρU,ρV,hW,hM,hMass,hE,hρU,hρV,hUL,hVL,hSum,hPU,hPV,hRU,hRV⟩:=
    plate_actual_single_coordinate_factor_distributions hd hτ hσ hσ'
  let U:=plateHelmholtzFactor s b F H
  let V:=plateModifiedFactor s b F H
  obtain ⟨u,hU⟩:=plate_actual_single_factor_regular_physical (z:=-s) hd i hUL hρU hRU hPU HP
  obtain ⟨v,hV⟩:=plate_actual_single_factor_regular_physical (z:=b) hd i hVL hρV hRV hPV HQ
  have hRep:F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>actualRadialTrial (explicitUnnormalizedRho d s τ u v) x i):=by
    filter_upwards [hU,hV] with x hx hy
    change U x=u*actualRadialTrial (plateActualGroundMode d (-s)) x i at hx
    change V x=v*actualRadialTrial (plateActualGroundMode d b) x i at hy
    change F x=_
    rw [←hSum x]
    change U x+V x=_
    rw [hx,hy]
    unfold actualRadialTrial explicitUnnormalizedRho plateActualGroundMode b
    ring
  have hn:u≠0∨v≠0:=by
    by_contra! h
    have Z:F=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=by
      filter_upwards [hRep] with x hx
      rw [hx]
      simp [explicitUnnormalizedRho,actualRadialTrial,h.1,h.2]
    have E:(∫x in actualOriginBall d,F x^2)=0:=by
      have E':(fun x=>F x^2)=ᵐ[volume.restrict (actualOriginBall d)] (fun _=>0):=
        Z.mono (fun x hx=>by change F x^2=0;rw [show F x=0 from hx];norm_num)
      rw [integral_congr_ae E',integral_zero]
    linarith only [hMass,E]
  exact ⟨F,G,H,i,u,v,hW,hM,hMass,hE,hn,hRep⟩

/-- The formerly external standard spectral witness is provided
entirely by the verified actual weak-H² ball graph. Only l=1 is used;
the fields for l=0 and l≥2 are vacuous, not assumptions. -/
def plate_actual_classical_first_sector_no_boundary {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ):
    PlateClassicalFirstSectorNoBoundary d σ τ:=by
  classical
  apply Classical.choice
  obtain ⟨F,G,H,i,u,v,hW,hM,hMass,hE,hn,hRep⟩:=plate_actual_first_regular_bessel_member hd hτ hσ hσ'
  exact ⟨⟨1,F,G,H,hW,hM,hMass,hE,by omega,by omega,fun _=>⟨i,u,v,hn,hRep⟩⟩⟩

/-- The explicit free shear residual vanishes at the actual first
algebraic frequency, now without any external spectral witness. -/
theorem plate_actual_ball_shear_unconditional {d:ℕ}(hd:2≤d){σ τ:ℝ}
    (hτ:0<τ)(hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1):
    explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0:=by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hm:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have E:= (div_lt_iff₀ hm).mp hσlo
    linarith [mul_comm σ ((d:ℝ)-1)]
  let D:=plate_actual_classical_first_sector_no_boundary hd hτ hσhi hσ'
  exact (plate_classical_first_sector_no_boundary_classification d hd hτ hσlo hσhi D).2.2

/-- Full same-volume free plate isoperimetric comparison and exact
rigidity on the actual bounded nonempty regular-open physical
domains with weak H² Rayleigh definition. No ball spectral existence,
angular selection, ODE regularity or natural boundary premise remains. -/
theorem actual_free_plate_equal_volume_unconditional
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty):
    let a:=plateEqualVolumeRadius Ω
    0<a ∧ volume (actualRadiusBall d a)=volume Ω ∧
    0<plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
    plateFirstRayleigh Ω σ τ≤plateFirstRayleigh (actualRadiusBall d a) σ τ ∧
      (plateFirstRayleigh Ω σ τ=plateFirstRayleigh (actualRadiusBall d a) σ τ ↔
        ∃y,Ω=actualCenteredRadiusBall a y):=by
  have hOpen:IsOpen Ω:=by rw [hΩ];exact isOpen_interior
  have ha:0<plateEqualVolumeRadius Ω:=(plate_equal_volume_radius hd Ω hOpen hbounded hnonempty).1
  have hT:0<(plateEqualVolumeRadius Ω)^2*τ:=mul_pos (pow_pos ha 2) hτ
  have hS:=plate_actual_ball_shear_unconditional hd hT hσlo hσhi
  exact actual_free_plate_equal_volume_single_spectral_input d hd hτ hσlo hσhi Ω hΩ hbounded hnonempty hS

#print axioms plate_radial_ae_pullback
#print axioms plate_actual_single_factor_regular_physical
#print axioms plate_actual_first_regular_bessel_member
#print axioms plate_actual_classical_first_sector_no_boundary
#print axioms plate_actual_ball_shear_unconditional
#print axioms actual_free_plate_equal_volume_unconditional
end
end ChasmanFreePlate
