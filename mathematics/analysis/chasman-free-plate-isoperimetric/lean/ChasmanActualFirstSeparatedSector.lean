import ChasmanActualDegreeOneSpectralNormalization

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

def plateBallMass {d:ℕ}(F:(Fin d→ℝ)→ℝ):ℝ:=
  ∫x in actualOriginBall d,F x^2

def plateBallGrad {d:ℕ}(G:Fin d→(Fin d→ℝ)→ℝ):ℝ:=
  ∑j,∫x in actualOriginBall d,(G j x)^2

def plateBallBend {d:ℕ}(σ:ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ):ℝ:=
  ∫x in actualOriginBall d,actualBending σ (fun j k=>H j k x)

/-- The actual physical weak form splits into the genuine integrated
bending term and the actual summed gradient energy. -/
theorem plate_ball_energy_split {d:ℕ}{σ τ:ℝ}{F:(Fin d→ℝ)→ℝ}
    {G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 (actualOriginBall d) F G H):
    (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateBallBend σ H+τ*plateBallGrad G := by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  have hG:Integrable (fun x=>∑j,(G j x)^2) μ:=by
    convert integrable_finset_sum' (Finset.univ:Finset (Fin d)) (fun j _=>(hH.2.1 j).integrable_sq) using 1
    funext x;simp only [Finset.sum_apply]
  have hE:Integrable (plateWeakEnergy σ τ G H) μ:=plate_weak_energy_integrable hH
  have hB:Integrable (fun x=>actualBending σ (fun j k=>H j k x)) μ:=by
    convert hE.sub (hG.const_mul τ) using 1
    funext x
    change actualBending σ (fun j k=>H j k x)=plateWeakEnergy σ τ G H x-τ*(∑j,(G j x)^2)
    unfold actualBending plateWeakEnergy actualHessSq actualTrace
    ring
  have E:plateWeakEnergy σ τ G H=(fun x=>actualBending σ (fun j k=>H j k x)+τ*(∑j,(G j x)^2)):=by
    funext x;rfl
  rw [E,integral_add hB (hG.const_mul τ),integral_const_mul,
    integral_finset_sum _ (fun j _=>(hH.2.1 j).integrable_sq)]
  rfl

theorem plate_ball_bend_nonneg {d:ℕ}{σ:ℝ}(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (H:Fin d→Fin d→(Fin d→ℝ)→ℝ):
    0≤plateBallBend σ H := by
  unfold plateBallBend
  apply integral_nonneg
  intro x
  let m:Fin d→Fin d→ℝ:=fun j k=>H j k x
  have h:=actual_bending_coercive hσ hσ' m
  have hsq:0≤actualHessSq m:=by unfold actualHessSq;positivity
  exact (mul_nonneg h.1.le hsq).trans h.2

/-- The novel degree-one selection step on an ACTUAL separated
positive-mass weak-H² minimizer of the ball. The only remaining
classical spectral/geometry inputs at this step are the radial
mean-zero Neumann bound and the exact polar gradient decomposition for
higher harmonics. The affine upper bound, form coercivity, strict
radial Bessel-root inequality, strict angular bound, and exclusion of
all non-degree-one first sectors are derived in Lean. No assumption
that any first sector is degree one is made. -/
theorem plate_actual_first_separated_degree_one
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (l:ℕ)(F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hm:0<plateBallMass F)
    (hFirst:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*plateBallMass F)
    (hRadial:l=0→∃ k:ℝ,0<k∧
      actualAlternating (actualBesselTerm ((d:ℝ)/2) (k^2))=0∧k^2*plateBallMass F≤plateBallGrad G)
    (hAngular:2≤l→∃ (ν:Measure ℝ)(f:ℝ→ℝ)(R:ℝ),
      (∀ᵐ r∂ν,0<r∧r<1) ∧ (∀ᵐ r∂ν,0≤f r) ∧
      Integrable f ν ∧ Integrable (fun r=>f r/r^2) ν ∧
      plateBallMass F=(∫r,f r ∂ν) ∧ 0≤R ∧
      plateBallGrad G=R+((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*(∫r,f r/r^2 ∂ν)) :
    l=1 := by
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hD:0<(d:ℝ)-1:=by linarith
  have hσ':0<1+((d:ℝ)-1)*σ:=by
    have E:-1<σ*((d:ℝ)-1):=(div_lt_iff₀ hD).mp hσlo
    linarith only [E]
  have hAff:=actual_ball_variational_affine_bound hd hτ.le hσhi hσ'
  have hB:=plate_ball_bend_nonneg hσhi hσ' H
  rw [plate_ball_energy_split hH] at hFirst
  by_cases h0:l=0
  · obtain ⟨k,hk,hroot,hg⟩:=hRadial h0
    have hr:=actual_radial_neumann_root_large hd hk hroot
    have Hbad:=actual_radial_excluded hd hτ hm hB hr hg hAff
    linarith only [Hbad,hFirst]
  · by_contra hOne
    have h2:2≤l:=by omega
    obtain ⟨ν,f,R,hr,hf,hfi,hwi,hMass,hR,hGrad⟩:=hAngular h2
    have hg:=actual_separated_angular_gradient hd h2 hr hf hfi hwi hm hMass hR hGrad
    have Hbad:=actual_high_degree_excluded hd h2 hτ hm hB hg hAff
    linarith only [Hbad,hFirst]

/-- Named classical spectral existence/representation facts for ONE
nonzero separated first mode. The fields and minimization assertion
are literal weak H² and actual integrals. This interface is an explicit
external mathematical premise, not an axiom or a Lean proof of any of
its fields. It does NOT assume degree-one selection or free shear.

The classical inputs correspond to compact elliptic spectral theory,
orthogonal spherical-harmonic projections, the radial Neumann root,
the standard polar angular gradient identity, regular degree-one
factorized ODE representation, and its natural first normal-moment
condition. The novel selection and remaining shear are proved below
conditional on these classical inputs. -/
structure PlateClassicalFirstSectorData (d:ℕ)(σ τ:ℝ) where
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
      (fun x=>actualRadialTrial (explicitUnnormalizedRho d (actualBallFrequency d σ τ) τ u v) x i)) ∧
    u*explicitBesselNormalMoment d (-actualBallFrequency d σ τ) (((d:ℝ)-1)*σ)+
      v*explicitBesselNormalMoment d (actualBallFrequency d σ τ+τ) (((d:ℝ)-1)*σ)=0

/-- From the explicit classical spectral package, actual degree-one
selection and the explicit free-shear residual at the actual first
frequency are derived together. The normal-moment normalization and
free shear use the actual energy and uniqueness of weak H² jets. -/
theorem plate_classical_first_sector_classification
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (D:PlateClassicalFirstSectorData d σ τ):
    D.l=1 ∧
      (∃ (i:Fin d)(u:ℝ),u≠0 ∧
        (D.F=ᵐ[volume.restrict (actualOriginBall d)]
          (fun x=>u*actualRadialTrial (explicitBallRho d (actualBallFrequency d σ τ) τ σ) x i))) ∧
      explicitBallShearResidual d (actualBallFrequency d σ τ) τ σ=0 := by
  have hl:=plate_actual_first_separated_degree_one d hd hτ hσlo hσhi D.l D.F D.G D.H
    D.weakGraph D.massPositive D.firstEnergy D.radialGradient D.angularGradient
  obtain ⟨i,u,v,hn,hF,hM⟩:=D.regularDegreeOne hl
  obtain ⟨hu,hγ,hv,hS⟩:=plate_actual_shear_from_regular_degree_one_minimizer d hd hτ hσlo hσhi
    D.F D.G D.H D.weakGraph D.firstEnergy i u v hn hF hM
  refine ⟨hl,⟨i,u,hu,?_⟩,hS⟩
  filter_upwards [hF] with x hx
  rw [hx]
  unfold actualRadialTrial explicitUnnormalizedRho explicitBallRho
  rw [hv]
  ring

/-- Entire physical-scale comparison relative to existence of a
separated classical first spectral witness satisfying the explicitly
listed classical spectral facts. In contrast to the previous version,
neither degree-one first-mode selection nor the free-shear equality
is a supplied premise. Existence and regularity of the classical
spectral witness itself are still external. -/
theorem actual_free_plate_equal_volume_relative_classical_sector
    (d:ℕ)(hd:2≤d){σ τ:ℝ}(hτ:0<τ)
    (hσlo:-1/((d:ℝ)-1)<σ)(hσhi:σ<1)
    (Ω:Set (Fin d→ℝ))(hΩ:Ω=interior (closure Ω))
    (hbounded:Bornology.IsBounded Ω)(hnonempty:Ω.Nonempty)
    (D:PlateClassicalFirstSectorData d σ ((plateEqualVolumeRadius Ω)^2*τ)):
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
    (plate_classical_first_sector_classification d hd (mul_pos (pow_pos ha 2) hτ) hσlo hσhi D).2.2
  exact actual_free_plate_equal_volume_single_spectral_input d hd hτ hσlo hσhi Ω hΩ hbounded hnonempty hS

#print axioms plate_actual_first_separated_degree_one
#print axioms plate_classical_first_sector_classification
#print axioms actual_free_plate_equal_volume_relative_classical_sector
end
end ChasmanFreePlate
