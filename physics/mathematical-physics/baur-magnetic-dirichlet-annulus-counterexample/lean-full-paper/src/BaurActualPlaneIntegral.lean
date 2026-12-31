import BaurActualMagneticPlaneEnergy

/-! Actual plane integrals of the covariant form and norm.
A single radial seam is allowed: its polar preimage has zero
two-dimensional Lebesgue measure, and the exact Jacobian is used. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate
namespace BaurAnnulus

def actualRadialCrossDensity (B:ℝ) (m n:ℕ) (U V d e:ℝ→ℂ) (r:ℝ):ℂ:=
  (starRingEnd ℂ) (d r)*e r +
    ((actualSlope B m r:ℂ)*(actualSlope B n r:ℂ))*(starRingEnd ℂ) (U r)*V r

theorem actual_polar_radial_seam_null (s:ℝ):
    ∀ᵐ p:ℝ×ℝ ∂((volume:Measure ℝ).prod (volume:Measure ℝ)),p.1≠s:=by
  have hs:MeasurableSet {p:ℝ×ℝ | p.1≠s}:=
    (measurableSet_singleton s).compl.preimage measurable_fst
  apply (MeasureTheory.Measure.ae_prod_iff_ae_ae hs).2
  have h:∀ᵐ r:ℝ ∂volume,r≠s:=by
    rw [ae_iff]
    simp
  filter_upwards [h] with r hr
  exact Filter.Eventually.of_forall fun _=>hr

theorem actual_plane_magnetic_cross_integral (B l u seam:ℝ) (hl:0≤l) (m n:ℕ)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seam→HasDerivAt V (e r) r):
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
    filter_upwards [actual_polar_radial_seam_null seam] with p hne hp
    have hn:‖Complex.polarCoord.symm p‖=p.1:=by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
    have hmem:Complex.polarCoord.symm p∈actualAnnulus l u ↔ p.1∈Ioo l u:=by
      change ‖Complex.polarCoord.symm p‖∈Ioo l u ↔ _
      rw [hn]
    by_cases hh:p.1∈Ioo l u
    · rw [Set.indicator_of_mem (hmem.mpr hh),Set.indicator_of_mem hh,
          ←actual_polar_point_eq p.1 p.2,
          actual_magnetic_polar_cross B m n U V p.1 p.2 (d p.1) (e p.1)
            hp.1 hp.2 (hU p.1 hh hne) (hV p.1 hh hne)]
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

theorem actual_plane_magnetic_orthogonal (B l u seam:ℝ) (hl:0≤l) (m n:ℕ) (hmn:m≠n)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seam→HasDerivAt V (e r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V) z)=0:=by
  rw [actual_plane_magnetic_cross_integral B l u seam hl m n U V d e hU hV,if_neg hmn,mul_zero]

theorem actual_plane_norm_real (l u:ℝ) (hl:0≤l) (m:ℕ) (U:ℝ→ℝ):
    (∫ z in actualAnnulus l u, ‖actualPlaneMode (m:ℤ) (fun r=>(U r:ℂ)) z‖^2)=
      2*Real.pi*(∫ r in Ioo l u,(U r)^2*r):=by
  have h:=actual_plane_cross_integral l u hl (m:ℤ) (m:ℤ)
    (fun r=>(U r:ℂ)) (fun r=>(U r:ℂ))
  simp only [Complex.conj_mul',Complex.conj_ofReal,if_true] at h
  have hg:(fun r:ℝ=>(r:ℂ)*(U r:ℂ)*(U r:ℂ))=
      (fun r:ℝ=>(((U r)^2*r:ℝ):ℂ)):=by
    funext r
    push_cast
    ring
  rw [hg] at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [_root_.integral_complex_ofReal,_root_.integral_complex_ofReal] at h
  rw [mul_comm (2*Real.pi)]
  exact_mod_cast h

theorem actual_plane_energy_real (B l u seam:ℝ) (hl:0≤l) (m:ℕ) (U d:ℝ→ℝ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticEnergyDensity B (actualPlaneMode (m:ℤ) (fun r=>(U r:ℂ))) z)=
      2*Real.pi*(∫ r in Ioo l u,((d r)^2+(actualSlope B m r)^2*(U r)^2)*r):=by
  have hc:∀ r∈Ioo l u,r≠seam→HasDerivAt (fun t=>(U t:ℂ)) (d r:ℂ) r:=
    fun r hr hs=>(hU r hr hs).ofReal_comp
  have h:=actual_plane_magnetic_cross_integral B l u seam hl m m
    (fun r=>(U r:ℂ)) (fun r=>(U r:ℂ)) (fun r=>(d r:ℂ)) (fun r=>(d r:ℂ)) hc hc
  simp only [actual_magnetic_self,if_true] at h
  have hg:(fun r:ℝ=>(r:ℂ)*actualRadialCrossDensity B m m
    (fun r=>(U r:ℂ)) (fun r=>(U r:ℂ)) (fun r=>(d r:ℂ)) (fun r=>(d r:ℂ)) r)=
    (fun r:ℝ=>((((d r)^2+(actualSlope B m r)^2*(U r)^2)*r:ℝ):ℂ)):=by
    funext r
    unfold actualRadialCrossDensity
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [hg,_root_.integral_complex_ofReal,_root_.integral_complex_ofReal] at h
  rw [mul_comm (2*Real.pi)]
  exact_mod_cast h

#print axioms BaurAnnulus.actual_polar_radial_seam_null
#print axioms BaurAnnulus.actual_plane_magnetic_cross_integral
#print axioms BaurAnnulus.actual_plane_magnetic_orthogonal
#print axioms BaurAnnulus.actual_plane_norm_real
#print axioms BaurAnnulus.actual_plane_energy_real
end BaurAnnulus

