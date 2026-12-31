import BaurGeneralPlaneZeroExtension

/-! Actual arbitrary-label annular form, allowing the two different
radial seams in the general cutoff construction. Orthogonality in
physical Cartesian energy follows from the already established
polar Jacobian and signed angular integration, not a formal
sum-of-radial-quotients premise. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal NNReal Topology ComplexConjugate
namespace BaurAnnulus
theorem actual_plane_magnetic_cross_two_seams (B l u seamU seamV:ℝ) (hl:0≤l) (m n:ℕ)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seamU→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seamV→HasDerivAt V (e r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V) z)=
    (∫ r in Ioo l u,(r:ℂ)*actualRadialCrossDensity B m n U V d e r) *
      (if m=n then (2*(Real.pi:ℂ)) else (0:ℂ)):=by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u)]
  rw [←Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target,
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V))
        (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V))
        (Complex.polarCoord.symm p) ∂((volume:Measure ℝ).prod (volume:Measure ℝ))) = _
  have hEq:∀ᵐ p:ℝ×ℝ ∂((volume:Measure ℝ).prod (volume:Measure ℝ)),
      p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V))
        (Complex.polarCoord.symm p) =
      (Ioo l u).indicator
        (fun r:ℝ=>(r:ℂ)*actualRadialCrossDensity B m n U V d e r) p.1 *
        actualAngularPhase ((n:ℤ)-(m:ℤ)) p.2:=by
    filter_upwards [actual_polar_radial_seam_null seamU,actual_polar_radial_seam_null seamV] with p hneU hneV hp
    have hn:‖Complex.polarCoord.symm p‖=p.1:=by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
    have hmem:Complex.polarCoord.symm p∈actualAnnulus l u ↔ p.1∈Ioo l u:=by
      change ‖Complex.polarCoord.symm p‖∈Ioo l u ↔ _
      rw [hn]
    by_cases hh:p.1∈Ioo l u
    · rw [Set.indicator_of_mem (hmem.mpr hh),Set.indicator_of_mem hh,
          ←actual_polar_point_eq p.1 p.2,
          actual_magnetic_polar_cross B m n U V p.1 p.2 (d p.1) (e p.1)
            hp.1 hp.2 (hU p.1 hh hneU) (hV p.1 hh hneV)]
      simp only [Complex.real_smul]
      unfold actualRadialCrossDensity
      ring
    · rw [Set.indicator_of_notMem (fun hz=>hh (hmem.mp hz)),Set.indicator_of_notMem hh]
      simp
  rw [setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [MeasureTheory.setIntegral_prod_mul
    ((Ioo l u).indicator (fun r:ℝ=>(r:ℂ)*actualRadialCrossDensity B m n U V d e r))
    (actualAngularPhase ((n:ℤ)-(m:ℤ))) (Ioi (0:ℝ)) (Ioo (-Real.pi) Real.pi),
    setIntegral_indicator measurableSet_Ioo]
  have hi:Ioi (0:ℝ) ∩ Ioo l u=Ioo l u:=by
    ext r
    constructor
    · exact fun hr=>hr.2
    · exact fun hr=>⟨hl.trans_lt hr.1,hr⟩
  rw [hi,actual_angular_phase_set_integral]
  simp [sub_eq_zero,eq_comm]

theorem actual_plane_magnetic_orthogonal_two_seams (B l u seamU seamV:ℝ) (hl:0≤l) (m n:ℕ) (hmn:m≠n)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seamU→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seamV→HasDerivAt V (e r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V) z)=0:=by
  rw [actual_plane_magnetic_cross_two_seams B l u seamU seamV hl m n U V d e hU hV,if_neg hmn,mul_zero]

def actualGenericAnnularMeasure (l u:ℝ):Measure ℂ:=volume.restrict (actualAnnulus l u)

theorem actual_generic_plane_zero_direction_inside {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (B:ℝ) (m:ℕ) (z q:ℂ) (hz:z∈actualAnnulus l u):
    actualMagneticDirectional B (actualGenericPlaneZero A m) z q=
      actualMagneticDirectional B (actualGenericPlaneMode A m) z q:=by
  have he:actualGenericPlaneZero A m=ᶠ[𝓝 z] actualGenericPlaneMode A m:=by
    filter_upwards [(actual_generic_annulus_open l u).mem_nhds hz] with w hw
    exact actual_generic_plane_zero_inside A hl m w hw
  unfold actualMagneticDirectional
  rw [he.fderiv_eq (𝕜:=ℝ),actual_generic_plane_zero_inside A hl m z hz]

theorem actual_generic_plane_memLp {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (m:ℕ):MemLp (actualGenericPlaneZero A m) 2 (actualGenericAnnularMeasure l u):=
  MemLp.mono_measure Measure.restrict_le_self (actual_generic_plane_zero_weak_H1 A hl hlu m).2.1

theorem actual_generic_magnetic_memLp {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (B:ℝ) (m:ℕ) (q:ℂ):
    MemLp (fun z=>actualMagneticDirectional B (actualGenericPlaneZero A m) z q)
      2 (actualGenericAnnularMeasure l u):=by
  let f:=actualGenericPlaneZero A m
  obtain ⟨K,hK⟩:=actual_generic_plane_zero_lipschitz A hl hlu m
  have hc:=actual_generic_plane_zero_compact A hlu m
  have hD:=actual_lipschitz_compact_fderiv_memLp f K hK hc q
  let G:=fun z:ℂ=>((B/2*(z.re*q.im-z.im*q.re):ℝ):ℂ)
  have hg:Continuous G:=by unfold G;fun_prop
  have hgf:MemLp (fun z=>G z*f z) 2 volume:=(hg.mul hK.continuous).memLp_of_hasCompactSupport hc.mul_left
  exact MemLp.mono_measure Measure.restrict_le_self ((hD.const_mul (-Complex.I)).add hgf)

theorem actual_generic_plane_mass_orthogonal {l u seamA seamD:ℝ}
    (A:ActualCompactRadialTrial l u seamA) (D:ActualCompactRadialTrial l u seamD)
    (hl:0<l) (m n:ℕ) (hmn:m≠n):
    (∫ z,(starRingEnd ℂ) (actualGenericPlaneZero A m z)*actualGenericPlaneZero D n z ∂actualGenericAnnularMeasure l u)=0:=by
  have he:(∫ z,(starRingEnd ℂ) (actualGenericPlaneZero A m z)*actualGenericPlaneZero D n z ∂actualGenericAnnularMeasure l u)=
      ∫ z,(starRingEnd ℂ) (actualGenericPlaneMode A m z)*actualGenericPlaneMode D n z ∂actualGenericAnnularMeasure l u:=by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_annulus_measurable l u)] with z hz
    rw [actual_generic_plane_zero_inside A hl m z hz,actual_generic_plane_zero_inside D hl n z hz]
  rw [he]
  exact actual_plane_orthogonal l u hl.le (m:ℤ) (n:ℤ) (by exact_mod_cast hmn)
    (fun r=>(A.U r:ℂ)) (fun r=>(D.U r:ℂ))

theorem actual_generic_plane_magnetic_orthogonal {l u seamA seamD:ℝ}
    (A:ActualCompactRadialTrial l u seamA) (D:ActualCompactRadialTrial l u seamD)
    (hl:0<l) (B:ℝ) (m n:ℕ) (hmn:m≠n):
    (∫ z,actualMagneticCross B (actualGenericPlaneZero A m) (actualGenericPlaneZero D n) z ∂actualGenericAnnularMeasure l u)=0:=by
  have he:(∫ z,actualMagneticCross B (actualGenericPlaneZero A m) (actualGenericPlaneZero D n) z ∂actualGenericAnnularMeasure l u)=
      ∫ z,actualMagneticCross B (actualGenericPlaneMode A m) (actualGenericPlaneMode D n) z ∂actualGenericAnnularMeasure l u:=by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_annulus_measurable l u)] with z hz
    unfold actualMagneticCross
    simp_rw [actual_generic_plane_zero_direction_inside A hl B m z _ hz,
      actual_generic_plane_zero_direction_inside D hl B n z _ hz]
  rw [he]
  exact actual_plane_magnetic_orthogonal_two_seams B l u seamA seamD hl.le m n hmn
    (fun r=>(A.U r:ℂ)) (fun r=>(D.U r:ℂ)) (fun r=>(A.D r:ℂ)) (fun r=>(D.D r:ℂ))
    (fun r hr hs=>(A.derivative r hr hs).ofReal_comp) (fun r hr hs=>(D.derivative r hr hs).ofReal_comp)

theorem actual_generic_plane_mass_integral {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (m:ℕ):
    (∫ z,‖actualGenericPlaneZero A m z‖^2 ∂actualGenericAnnularMeasure l u)=
      2*Real.pi*(∫ r in l..u,(A.U r)^2*r):=by
  have he:(∫ z,‖actualGenericPlaneZero A m z‖^2 ∂actualGenericAnnularMeasure l u)=
      ∫ z,‖actualGenericPlaneMode A m z‖^2 ∂actualGenericAnnularMeasure l u:=by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_annulus_measurable l u)] with z hz
    rw [actual_generic_plane_zero_inside A hl m z hz]
  rw [he,intervalIntegral.integral_of_le hlu,integral_Ioc_eq_integral_Ioo]
  exact actual_plane_norm_real l u hl.le m A.U

theorem actual_generic_plane_energy_integral {l u seam:ℝ} (A:ActualCompactRadialTrial l u seam)
    (hl:0<l) (hlu:l≤u) (B:ℝ) (m:ℕ):
    (∫ z,actualMagneticEnergyDensity B (actualGenericPlaneZero A m) z ∂actualGenericAnnularMeasure l u)=
      2*Real.pi*(∫ r in l..u,((A.D r)^2+(actualSlope B m r)^2*(A.U r)^2)*r):=by
  have he:(∫ z,actualMagneticEnergyDensity B (actualGenericPlaneZero A m) z ∂actualGenericAnnularMeasure l u)=
      ∫ z,actualMagneticEnergyDensity B (actualGenericPlaneMode A m) z ∂actualGenericAnnularMeasure l u:=by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (actual_annulus_measurable l u)] with z hz
    unfold actualMagneticEnergyDensity
    simp_rw [actual_generic_plane_zero_direction_inside A hl B m z _ hz]
  rw [he,intervalIntegral.integral_of_le hlu,integral_Ioc_eq_integral_Ioo]
  exact actual_plane_energy_real B l u seam hl.le m A.U A.D A.derivative

theorem actual_general_plane_mass_energy (B:ℝ) (hB:0<B) (m:ℕ) (α u nu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (hα:0<α) (hsmall:α≤1/2) (hu:1≤u):
    let A:=actualGeneralCompactRadial B hB m α u nu E hα hsmall hu
    let μ:=actualGenericAnnularMeasure (actualRadius B α) (actualRadius B u)
    (∫ z,‖actualGenericPlaneZero A m z‖^2 ∂μ)=
      2*Real.pi*((2/B)^m/B)*actualGeneralTrialN m α u nu E ∧
    (∫ z,actualMagneticEnergyDensity B (actualGenericPlaneZero A m) z ∂μ)=
      2*Real.pi*((2/B)^m/B)*(B*actualGeneralTrialN m α u nu E+2*B*actualGeneralTrialQ m α u nu E):=by
  dsimp only
  have hl:=actual_radius_positive B α hB hα
  have hlu:=actual_radius_monotone B hB (show α≤u by linarith)
  have h:=actual_general_physical_radial_integrals B hB m α u nu E hα hsmall hu
  rw [actual_generic_plane_mass_integral _ hl hlu m,actual_generic_plane_energy_integral _ hl hlu B m]
  change 2*Real.pi*(∫ r in actualRadius B α..actualRadius B u,(actualGeneralPhysicalU B m α u nu E r)^2*r)=_ ∧
      2*Real.pi*(∫ r in actualRadius B α..actualRadius B u,
        ((actualGeneralPhysicalD B m α u nu E r)^2+(actualSlope B m r)^2*(actualGeneralPhysicalU B m α u nu E r)^2)*r)=_
  rw [h.1,h.2]
  constructor <;> ring

#print axioms BaurAnnulus.actual_plane_magnetic_cross_two_seams
#print axioms BaurAnnulus.actual_plane_magnetic_orthogonal_two_seams
#print axioms BaurAnnulus.actual_generic_plane_zero_direction_inside
#print axioms BaurAnnulus.actual_generic_plane_memLp
#print axioms BaurAnnulus.actual_generic_magnetic_memLp
#print axioms BaurAnnulus.actual_generic_plane_mass_orthogonal
#print axioms BaurAnnulus.actual_generic_plane_magnetic_orthogonal
#print axioms BaurAnnulus.actual_generic_plane_mass_integral
#print axioms BaurAnnulus.actual_generic_plane_energy_integral
#print axioms BaurAnnulus.actual_general_plane_mass_energy
end BaurAnnulus
