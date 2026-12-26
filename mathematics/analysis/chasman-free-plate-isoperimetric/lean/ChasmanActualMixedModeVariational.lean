import ChasmanActualMixedModeGreenFlux

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

lemma plate_ball_weak_partial_add {d:ℕ}(j:Fin d)
    {F F' D D':(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hF':MemLp F' 2 (volume.restrict (actualOriginBall d)))
    (hD:MemLp D 2 (volume.restrict (actualOriginBall d)))
    (hD':MemLp D' 2 (volume.restrict (actualOriginBall d)))
    (hW:PlateWeakPartialOn (actualOriginBall d) j F D)
    (hW':PlateWeakPartialOn (actualOriginBall d) j F' D'):
    PlateWeakPartialOn (actualOriginBall d) j (fun x=>F x+F' x) (fun x=>D x+D' x):=by
  intro φ hφ hφS hφΩ
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  have hφL:MemLp φ 2 μ:=by
    change MemLp φ 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall hφ.continuous
  have hφDL:MemLp (platePartial φ j) 2 μ:=by
    change MemLp (platePartial φ j) 2 (volume.restrict (actualOriginBall d))
    rw [actual_originBall_eq_radiusBall]
    exact plate_memLp_continuous_radiusBall ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have HF:Integrable (fun x=>F x*platePartial φ j x) μ:=hF.integrable_mul hφDL
  have HF':Integrable (fun x=>F' x*platePartial φ j x) μ:=hF'.integrable_mul hφDL
  have HD:Integrable (fun x=>D x*φ x) μ:=hD.integrable_mul hφL
  have HD':Integrable (fun x=>D' x*φ x) μ:=hD'.integrable_mul hφL
  simp_rw [add_mul]
  rw [integral_add HF HF',integral_add HD HD',
    hW φ hφ hφS hφΩ,hW' φ hφ hφS hφΩ]
  ring

theorem plate_ball_weakH2_add {d:ℕ}
    {F F':(Fin d→ℝ)→ℝ}{G G':Fin d→(Fin d→ℝ)→ℝ}{H H':Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hH':PlateWeakH2 (actualOriginBall d) F' G' H'):
    PlateWeakH2 (actualOriginBall d) (fun x=>F x+F' x)
      (fun j x=>G j x+G' j x) (fun j k x=>H j k x+H' j k x):=
  ⟨hH.1.add hH'.1,fun j=>(hH.2.1 j).add (hH'.2.1 j),
    fun j k=>(hH.2.2.1 j k).add (hH'.2.2.1 j k),
    fun j=>plate_ball_weak_partial_add j hH.1 hH'.1 (hH.2.1 j) (hH'.2.1 j)
      (hH.2.2.2.1 j) (hH'.2.2.2.1 j),
    fun j k=>plate_ball_weak_partial_add k (hH.2.1 j) (hH'.2.1 j) (hH.2.2.1 j k) (hH'.2.2.1 j k)
      (hH.2.2.2.2 j k) (hH'.2.2.2.2 j k)⟩

lemma plate_ball_radial_coordinate_mean_zero {d:ℕ}(ρ:ℝ→ℝ)(i:Fin d):
    (∫ x in actualOriginBall d,actualRadialTrial ρ x i)=0 := by
  have H:=actual_ball_integral_neg (fun x=>actualRadialTrial ρ x i)
  have E(x:Fin d→ℝ):actualRadialTrial ρ (-x) i= -actualRadialTrial ρ x i:=by
    unfold actualRadialTrial actualUnit
    rw [actual_radius_neg,Pi.neg_apply,neg_div,mul_neg]
  simp only [E,integral_neg] at H
  linarith only [H]

namespace ActualRegularBesselMode
variable {d:ℕ}{s τ c CJ CI:ℝ}(M:ActualRegularBesselMode d s τ c CJ CI)

/-- Arbitrary linear mixed trial is in the true weak H² domain whenever
its two pure modes are. Concrete entire providers below supply both
memberships, independently of natural boundary conditions. -/
theorem mixed_ball_weakH2 (u v:ℝ)(i:Fin d)
    (hJ:PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial M.J x i)
      (fun j x=>actualTrialGradient M.J M.Jd x i j)
      (fun j k x=>actualTrialHessian M.J M.Jd M.Jdd x i j k))
    (hI:PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial M.I x i)
      (fun j x=>actualTrialGradient M.I M.Id x i j)
      (fun j k x=>actualTrialHessian M.I M.Id M.Idd x i j k)):
    PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial (M.mixRho u v) x i)
      (fun j x=>actualTrialGradient (M.mixRho u v) (M.mixA u v) x i j)
      (fun j k x=>actualTrialHessian (M.mixRho u v) (M.mixA u v) (M.mixP u v) x i j k):=by
  have H:=plate_ball_weakH2_add (plate_weakH2_const_mul u hJ) (plate_weakH2_const_mul v hI)
  convert H using 1
  · funext x;unfold actualRadialTrial mixRho;ring
  · funext j x;unfold actualTrialGradient mixRho mixA;simp only [div_eq_mul_inv];ring
  · funext j k x;unfold actualTrialHessian actualTrialQ mixRho mixA mixP;simp only [div_eq_mul_inv];ring

/-- The arbitrary-coefficient mixed boundary flux is nonnegative at
the actual first ball frequency. The proof uses genuine admissible
Rayleigh trials for every pair of coefficients, not an abstract PSD
assumption. -/
theorem mixed_ball_flux_nonnegative (hd:2≤d){σ:ℝ}
    (hσ:c=((d:ℝ)-1)*σ)(hτ:0≤τ)(hσhi:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (hω:plateFirstRayleigh (actualOriginBall d) σ τ=s*(s+τ))
    (u v:ℝ)
    (hPure:∀i:Fin d,
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.J x i)
        (fun j x=>actualTrialGradient M.J M.Jd x i j)
        (fun j k x=>actualTrialHessian M.J M.Jd M.Jdd x i j k) ∧
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.I x i)
        (fun j x=>actualTrialGradient M.I M.Id x i j)
        (fun j k x=>actualTrialHessian M.I M.Id M.Idd x i j k)):
    0≤M.mixedFlux u v 1 := by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  let ρ:=M.mixRho u v
  let A:=M.mixA u v
  let P:=M.mixP u v
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hH(i:Fin d):PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial ρ x i) (fun j x=>actualTrialGradient ρ A x i j)
      (fun j k x=>actualTrialHessian ρ A P x i j k):=M.mixed_ball_weakH2 u v i (hPure i).1 (hPure i).2
  have hE(i:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ ρ A P (x-0) i) μ:=by
    simp only [sub_zero];exact plate_weak_energy_integrable (hH i)
  have hMa(i:Fin d):Integrable (fun x=>actualPlateTrialMass ρ (x-0) i) μ:=by
    simp only [sub_zero];exact (hH i).1.integrable_sq
  have hBound(i:Fin d):0≤(∫x,actualPlateTrialEnergy σ τ ρ A P x i ∂μ)-
      ω*(∫x,actualPlateTrialMass ρ x i ∂μ):=by
    have H:=plate_first_rayleigh_lower (actualOriginBall d) hτ hσhi hσ'
      (fun x=>actualRadialTrial ρ x i) (fun j x=>actualTrialGradient ρ A x i j)
      (fun j k x=>actualTrialHessian ρ A P x i j k) (hH i) (plate_ball_radial_coordinate_mean_zero ρ i)
    exact sub_nonneg.mpr H
  have hS:=(actual_integrated_plate_combined μ σ τ ω ρ A P 0 hE hMa).2
  simp only [sub_zero] at hS
  change (∫x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω ρ A P x)=
      ∑i:Fin d,((∫x,actualPlateTrialEnergy σ τ ρ A P x i ∂μ)-
      ω*(∫x,actualPlateTrialMass ρ x i ∂μ)) at hS
  rw [M.mixed_ball_combined_boundary hd u v hσ hω] at hS
  have hAll:0≤((d:ℝ)*actualBallVolume d)*M.mixedFlux u v 1:=by rw [hS];exact Finset.sum_nonneg (fun i _=>hBound i)
  have hC:0<(d:ℝ)*actualBallVolume d:=mul_pos (by exact_mod_cast (show 0<d by omega)) (actual_ball_volume_positive d)
  exact (mul_nonneg_iff_of_pos_left hC).1 hAll

/-- If an actual first mode is the arbitrary mixed trial coordinate,
its exact boundary quadratic deficit is zero, using AE equality and
uniqueness of the actual weak jets. No moment or shear is assumed. -/
theorem mixed_ball_flux_zero_of_actual_minimizer (hd:2≤d){σ:ℝ}
    (hσ:c=((d:ℝ)-1)*σ)(hω:plateFirstRayleigh (actualOriginBall d) σ τ=s*(s+τ))
    (u v:ℝ)(i:Fin d)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ)
    (hH:PlateWeakH2 (actualOriginBall d) F G H)
    (hF:F=ᵐ[volume.restrict (actualOriginBall d)] (fun x=>actualRadialTrial (M.mixRho u v) x i))
    (hFirst:(∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,F x^2))
    (hPure:∀j:Fin d,
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.J x j)
        (fun k x=>actualTrialGradient M.J M.Jd x j k)
        (fun k l x=>actualTrialHessian M.J M.Jd M.Jdd x j k l) ∧
      PlateWeakH2 (actualOriginBall d) (fun x=>actualRadialTrial M.I x j)
        (fun k x=>actualTrialGradient M.I M.Id x j k)
        (fun k l x=>actualTrialHessian M.I M.Id M.Idd x j k l)):
    M.mixedFlux u v 1=0 := by
  let μ:Measure (Fin d→ℝ):=volume.restrict (actualOriginBall d)
  let ρ:=M.mixRho u v
  let A:=M.mixA u v
  let P:=M.mixP u v
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  have hMix(j:Fin d):PlateWeakH2 (actualOriginBall d)
      (fun x=>actualRadialTrial ρ x j) (fun k x=>actualTrialGradient ρ A x j k)
      (fun k l x=>actualTrialHessian ρ A P x j k l):=M.mixed_ball_weakH2 u v j (hPure j).1 (hPure j).2
  have hJets:=plate_ball_weakH2_jet_unique hH (hMix i) hF
  have hE:(∫x,plateWeakEnergy σ τ G H x ∂μ)=∫x,actualPlateTrialEnergy σ τ ρ A P x i ∂μ:=by
    apply integral_congr_ae
    filter_upwards [eventually_all.2 hJets.1,eventually_all.2 (fun j=>eventually_all.2 (hJets.2 j))] with x hg hh
    unfold plateWeakEnergy actualPlateTrialEnergy
    simp_rw [hg,hh]
  have hMass:(∫x,F x^2 ∂μ)=∫x,actualPlateTrialMass ρ x i ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx];rfl
  change _=ω*(∫x,F x^2 ∂μ) at hFirst
  rw [hE,hMass] at hFirst
  have hEi(j:Fin d):Integrable (fun x=>actualPlateTrialEnergy σ τ ρ A P (x-0) j) μ:=by
    simp only [sub_zero];exact plate_weak_energy_integrable (hMix j)
  have hMi(j:Fin d):Integrable (fun x=>actualPlateTrialMass ρ (x-0) j) μ:=by
    simp only [sub_zero];exact (hMix j).1.integrable_sq
  have hS:=(actual_integrated_plate_combined μ σ τ ω ρ A P 0 hEi hMi).2
  simp only [sub_zero] at hS
  change (∫x in actualOriginBall d,trialCombinedPhysicalDensity σ τ ω ρ A P x)=
      ∑j:Fin d,((∫x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x j)-
      ω*(∫x in actualOriginBall d,actualPlateTrialMass ρ x j)) at hS
  rw [M.mixed_ball_combined_boundary hd u v hσ hω] at hS
  simp_rw [actual_ball_coordinate_energy_symmetry σ τ ρ A P _ i,
    actual_ball_coordinate_mass_symmetry ρ _ i] at hS
  change (∫x in actualOriginBall d,actualPlateTrialEnergy σ τ ρ A P x i)=
    ω*(∫x in actualOriginBall d,actualPlateTrialMass ρ x i) at hFirst
  simp_rw [hFirst,sub_self,Finset.sum_const_zero] at hS
  exact (mul_eq_zero.mp hS).resolve_left (mul_pos (by exact_mod_cast (show 0<d by omega))
    (actual_ball_volume_positive d)).ne'

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.mixed_ball_flux_nonnegative
#print axioms ActualRegularBesselMode.mixed_ball_flux_zero_of_actual_minimizer
end
end ChasmanFreePlate
