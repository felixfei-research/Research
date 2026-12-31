import BaurDiskPhysicalOrigin

/-! Extension of the physical angular/covariant polar proof to every
signed integer angular label and complex radial amplitudes, needed for
the disk Fourier-sector comparison. The previous nonnegative labels
are used as providers; negative labels are handled by complex
conjugation, not by postulating their angular energy. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate
namespace BaurAnnulus

def actualSignedSlope (B:ℝ) (m:ℤ) (r:ℝ):ℝ:=(m:ℝ)/r-B*r/2

theorem actual_angular_phase_neg_conjugate (m:ℤ) (θ:ℝ):
    actualAngularPhase (-m) θ=(starRingEnd ℂ) (actualAngularPhase m θ):=by
  unfold actualAngularPhase
  rw [←Complex.exp_conj]
  congr 1
  simp

theorem actual_signed_plane_mode_neg (m:ℤ) (U:ℝ→ℂ):
    actualPlaneMode (-m) U=(fun z=>(starRingEnd ℂ) (actualPlaneMode m (fun r=>(starRingEnd ℂ) (U r)) z)):=by
  funext z
  unfold actualPlaneMode
  rw [actual_angular_phase_neg_conjugate,map_mul,Complex.conj_conj]

theorem actual_signed_plane_mode_differentiable (m:ℤ) (U:ℝ→ℂ) (z:ℂ) (hz:z≠0)
    (hU:DifferentiableAt ℝ U ‖z‖):DifferentiableAt ℝ (actualPlaneMode m U) z:=by
  cases m with
  | ofNat n => exact actual_plane_mode_differentiable n U z hz hU
  | negSucc n =>
    rw [show Int.negSucc n=-(↑(n+1):ℤ) by omega,actual_signed_plane_mode_neg]
    have hC:DifferentiableAt ℝ (fun r=>(starRingEnd ℂ) (U r)) ‖z‖:=
      Complex.conjCLE.differentiableAt.comp ‖z‖ hU
    exact Complex.conjCLE.differentiableAt.comp z
      (actual_plane_mode_differentiable (n+1) (fun r=>(starRingEnd ℂ) (U r)) z hz hC)

theorem actual_signed_polar_point_mode (m:ℤ) (U:ℝ→ℂ) (r θ:ℝ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi):
    actualPlaneMode m U (actualPolarPoint r θ)=U r*actualAngularPhase m θ:=by
  rw [actual_polar_point_eq]
  exact actual_polar_mode m U (r,θ) ⟨hr,hθ⟩

theorem actual_signed_polar_radial_differential (m:ℤ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    (fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ)) (actualRadialUnit θ)
      = d*actualAngularPhase m θ:=by
  have hn:=actual_polar_point_norm r θ hr.le
  have hz:actualPolarPoint r θ≠0:=by
    intro hz
    rw [hz,norm_zero] at hn
    linarith
  have hd:=actual_signed_plane_mode_differentiable m U (actualPolarPoint r θ) hz
    (by rw [hn]; exact hU.differentiableAt)
  have hc:HasDerivAt (fun t:ℝ=>actualPolarPoint t θ) (actualRadialUnit θ) r:=by
    have hd0:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
    simpa [actualPolarPoint] using hd0.mul_const (actualRadialUnit θ)
  have hdf:HasFDerivAt (actualPlaneMode m U)
      (fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ)) (actualPolarPoint r θ):=
    hd.hasFDerivAt
  have h1:HasDerivAt (fun t:ℝ=>actualPlaneMode m U (actualPolarPoint t θ))
      ((fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ)) (actualRadialUnit θ)) r:=
    by simpa only [Function.comp_def] using hdf.comp_hasDerivAt r hc
  have h2:HasDerivAt (fun t:ℝ=>actualPlaneMode m U (actualPolarPoint t θ))
      (d*actualAngularPhase m θ) r:=by
    apply (hU.mul_const (actualAngularPhase m θ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact actual_signed_polar_point_mode m U t θ ht hθ
  exact h1.unique h2

theorem actual_signed_polar_tangential_differential (m:ℤ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    (fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ))
      (Complex.I*actualRadialUnit θ)=
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase m θ))/(r:ℂ):=by
  have hn:=actual_polar_point_norm r θ hr.le
  have hz:actualPolarPoint r θ≠0:=by
    intro hz
    rw [hz,norm_zero] at hn
    linarith
  have hd:=actual_signed_plane_mode_differentiable m U (actualPolarPoint r θ) hz
    (by rw [hn]; exact hU.differentiableAt)
  have hu:HasDerivAt actualRadialUnit (Complex.I*actualRadialUnit θ) θ:=by
    unfold actualRadialUnit
    simpa using actual_angular_phase_derivative (-1) θ
  have hc:HasDerivAt (fun t:ℝ=>actualPolarPoint r t) ((r:ℂ)*(Complex.I*actualRadialUnit θ)) θ:=
    hu.const_mul (r:ℂ)
  have hdf:HasFDerivAt (actualPlaneMode m U)
      (fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ)) (actualPolarPoint r θ):=
    hd.hasFDerivAt
  have h1:HasDerivAt (fun t:ℝ=>actualPlaneMode m U (actualPolarPoint r t))
      ((fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ))
        ((r:ℂ)*(Complex.I*actualRadialUnit θ))) θ:=by simpa only [Function.comp_def] using hdf.comp_hasDerivAt θ hc
  have h2:HasDerivAt (fun t:ℝ=>actualPlaneMode m U (actualPolarPoint r t))
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase m θ)) θ:=by
    have hPhase:= (actual_angular_phase_derivative m θ).const_mul (U r)
    apply (show HasDerivAt (fun t:ℝ=>U r*actualAngularPhase m t)
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase m θ)) θ by simpa using hPhase).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact actual_signed_polar_point_mode m U r t hr ht
  have he:=h1.unique h2
  change (fderiv ℝ (actualPlaneMode m U) (actualPolarPoint r θ))
    ((r:ℂ)*(Complex.I*actualRadialUnit θ)) = _ at he
  rw [←Complex.real_smul,map_smul,Complex.real_smul] at he
  apply (eq_div_iff (by exact_mod_cast hr.ne')).2
  simpa [mul_comm] using he

theorem actual_signed_magnetic_polar_radial (B:ℝ) (m:ℤ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    actualMagneticDirectional B (actualPlaneMode m U) (actualPolarPoint r θ)
      (actualRadialUnit θ)=-Complex.I * (d*actualAngularPhase m θ):=by
  unfold actualMagneticDirectional
  rw [actual_signed_polar_radial_differential m U r θ d hr hθ hU,actual_polar_gauge_radial]
  simp

theorem actual_signed_magnetic_polar_tangent (B:ℝ) (m:ℤ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    actualMagneticDirectional B (actualPlaneMode m U) (actualPolarPoint r θ)
      (Complex.I*actualRadialUnit θ)=
      -(actualSignedSlope B m r:ℂ)*U r*actualAngularPhase m θ:=by
  unfold actualMagneticDirectional
  rw [actual_signed_polar_tangential_differential m U r θ d hr hθ hU,
      actual_polar_gauge_tangent,actual_signed_polar_point_mode m U r θ hr hθ]
  unfold actualSignedSlope
  push_cast
  have hrc:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem actual_signed_magnetic_polar_cross (B:ℝ) (m n:ℤ) (U V:ℝ→ℂ) (r θ:ℝ) (d e:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r) (hV:HasDerivAt V e r):
    actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V) (actualPolarPoint r θ)=
      ((starRingEnd ℂ) d*e + ((actualSignedSlope B m r:ℂ)*(actualSignedSlope B n r:ℂ))*
        (starRingEnd ℂ) (U r)*V r)*actualAngularPhase (n-m) θ:=by
  rw [actual_magnetic_cross_rotation B _ _ _ (actualRadialUnit θ) (actual_radial_unit_norm θ),
      actual_signed_magnetic_polar_radial B m U r θ d hr hθ hU,
      actual_signed_magnetic_polar_radial B n V r θ e hr hθ hV,
      actual_signed_magnetic_polar_tangent B m U r θ d hr hθ hU,
      actual_signed_magnetic_polar_tangent B n V r θ e hr hθ hV]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  calc
    _=((starRingEnd ℂ) d*e + ((actualSignedSlope B m r:ℂ)*(actualSignedSlope B n r:ℂ))*
        (starRingEnd ℂ) (U r)*V r)*
      ((starRingEnd ℂ) (actualAngularPhase m θ)*actualAngularPhase n θ):=by
        ring_nf
        simp [Complex.I_sq]
    _=_:=by rw [actual_angular_phase_conj_mul]

def actualSignedRadialCrossDensity (B:ℝ) (m n:ℤ) (U V d e:ℝ→ℂ) (r:ℝ):ℂ:=
  (starRingEnd ℂ) (d r)*e r +
    ((actualSignedSlope B m r:ℂ)*(actualSignedSlope B n r:ℂ))*(starRingEnd ℂ) (U r)*V r

theorem actual_signed_plane_magnetic_cross_integral (B l u seam:ℝ) (hl:0≤l) (m n:ℤ)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seam→HasDerivAt V (e r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V) z)=
    (∫ r in Ioo l u,(r:ℂ)*actualSignedRadialCrossDensity B m n U V d e r) *
      (if m=n then (2*(Real.pi:ℂ)) else (0:ℂ)):=by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u)]
  rw [←Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target,
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V))
        (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V))
        (Complex.polarCoord.symm p) ∂((volume:Measure ℝ).prod (volume:Measure ℝ))) = _
  have hEq:∀ᵐ p:ℝ×ℝ ∂((volume:Measure ℝ).prod (volume:Measure ℝ)),
      p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
      p.1 • (actualAnnulus l u).indicator
        (actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V))
        (Complex.polarCoord.symm p) =
      (Ioo l u).indicator
        (fun r:ℝ=>(r:ℂ)*actualSignedRadialCrossDensity B m n U V d e r) p.1 *
        actualAngularPhase (n-m) p.2:=by
    filter_upwards [actual_polar_radial_seam_null seam] with p hne hp
    have hn:‖Complex.polarCoord.symm p‖=p.1:=by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
    have hmem:Complex.polarCoord.symm p∈actualAnnulus l u ↔ p.1∈Ioo l u:=by
      change ‖Complex.polarCoord.symm p‖∈Ioo l u ↔ _
      rw [hn]
    by_cases hh:p.1∈Ioo l u
    · rw [Set.indicator_of_mem (hmem.mpr hh),Set.indicator_of_mem hh,
          ←actual_polar_point_eq p.1 p.2,
          actual_signed_magnetic_polar_cross B m n U V p.1 p.2 (d p.1) (e p.1)
            hp.1 hp.2 (hU p.1 hh hne) (hV p.1 hh hne)]
      simp only [Complex.real_smul]
      unfold actualSignedRadialCrossDensity
      ring
    · rw [Set.indicator_of_notMem (fun hz=>hh (hmem.mp hz)),Set.indicator_of_notMem hh]
      simp
  rw [setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  rw [MeasureTheory.setIntegral_prod_mul
    ((Ioo l u).indicator (fun r:ℝ=>(r:ℂ)*actualSignedRadialCrossDensity B m n U V d e r))
    (actualAngularPhase (n-m)) (Ioi (0:ℝ)) (Ioo (-Real.pi) Real.pi),
    setIntegral_indicator measurableSet_Ioo]
  have hi:Ioi (0:ℝ) ∩ Ioo l u=Ioo l u:=by
    ext r
    constructor
    · exact fun hr=>hr.2
    · exact fun hr=>⟨hl.trans_lt hr.1,hr⟩
  rw [hi,actual_angular_phase_set_integral]
  simp [sub_eq_zero,eq_comm]

theorem actual_signed_plane_magnetic_orthogonal (B l u seam:ℝ) (hl:0≤l) (m n:ℤ) (hmn:m≠n)
    (U V d e:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r)
    (hV:∀ r∈Ioo l u,r≠seam→HasDerivAt V (e r) r):
    (∫ z in actualAnnulus l u,
      actualMagneticCross B (actualPlaneMode m U) (actualPlaneMode n V) z)=0:=by
  rw [actual_signed_plane_magnetic_cross_integral B l u seam hl m n U V d e hU hV,if_neg hmn,mul_zero]


theorem actual_plane_norm_complex (l u:ℝ) (hl:0≤l) (m:ℤ) (U:ℝ→ℂ):
    (∫ z in actualAnnulus l u,‖actualPlaneMode m U z‖^2)=
      2*Real.pi*(∫ r in Ioo l u,‖U r‖^2*r):=by
  have h:=actual_plane_cross_integral l u hl m m U U
  simp only [Complex.conj_mul',if_true] at h
  have hg:(fun r:ℝ=>(r:ℂ)*(starRingEnd ℂ) (U r)*U r)=
      (fun r:ℝ=>(((‖U r‖^2*r:ℝ):ℂ))) :=by
    funext r
    rw [mul_assoc,Complex.conj_mul']
    push_cast
    ring
  rw [hg] at h
  simp_rw [←Complex.ofReal_pow] at h
  rw [_root_.integral_complex_ofReal,_root_.integral_complex_ofReal] at h
  rw [mul_comm (2*Real.pi)]
  exact_mod_cast h

theorem actual_signed_plane_energy_complex (B l u seam:ℝ) (hl:0≤l) (m:ℤ) (U d:ℝ→ℂ)
    (hU:∀ r∈Ioo l u,r≠seam→HasDerivAt U (d r) r):
    (∫ z in actualAnnulus l u,actualMagneticEnergyDensity B (actualPlaneMode m U) z)=
      2*Real.pi*(∫ r in Ioo l u,(‖d r‖^2+(actualSignedSlope B m r)^2*‖U r‖^2)*r):=by
  have h:=actual_signed_plane_magnetic_cross_integral B l u seam hl m m U U d d hU hU
  simp only [actual_magnetic_self,if_true] at h
  have hg:(fun r:ℝ=>(r:ℂ)*actualSignedRadialCrossDensity B m m U U d d r)=
      (fun r:ℝ=>((((‖d r‖^2+(actualSignedSlope B m r)^2*‖U r‖^2)*r:ℝ):ℂ))):=by
    funext r
    unfold actualSignedRadialCrossDensity
    calc
      _=(r:ℂ)*((starRingEnd ℂ) (d r)*d r+
        (actualSignedSlope B m r:ℂ)^2*((starRingEnd ℂ) (U r)*U r)):=by ring
      _=_:=by
        rw [Complex.conj_mul',Complex.conj_mul']
        push_cast
        ring
  rw [hg,_root_.integral_complex_ofReal,_root_.integral_complex_ofReal] at h
  rw [mul_comm (2*Real.pi)]
  exact_mod_cast h

#print axioms BaurAnnulus.actual_angular_phase_neg_conjugate
#print axioms BaurAnnulus.actual_signed_plane_mode_neg
#print axioms BaurAnnulus.actual_signed_plane_mode_differentiable
#print axioms BaurAnnulus.actual_signed_polar_point_mode
#print axioms BaurAnnulus.actual_signed_polar_radial_differential
#print axioms BaurAnnulus.actual_signed_polar_tangential_differential
#print axioms BaurAnnulus.actual_signed_magnetic_polar_radial
#print axioms BaurAnnulus.actual_signed_magnetic_polar_tangent
#print axioms BaurAnnulus.actual_signed_magnetic_polar_cross
#print axioms BaurAnnulus.actual_signed_plane_magnetic_cross_integral
#print axioms BaurAnnulus.actual_signed_plane_magnetic_orthogonal
#print axioms BaurAnnulus.actual_plane_norm_complex
#print axioms BaurAnnulus.actual_signed_plane_energy_complex
end BaurAnnulus
