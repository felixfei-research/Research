import BaurActualPolarDifferential

/-! The actual magnetic covariant differential in the symmetric gauge,
and the physical Cartesian-to-polar energy identity. All evaluations
use the Fréchet differential of the plane mode; rotation of the
orthonormal basis is proved algebraically. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate
namespace BaurAnnulus

def actualMagneticDirectional (B:ℝ) (f:ℂ→ℂ) (z v:ℂ):ℂ :=
  -Complex.I * (fderiv ℝ f z) v +
    ((B/2*(z.re*v.im-z.im*v.re):ℝ):ℂ)*f z

def actualMagneticCross (B:ℝ) (f g:ℂ→ℂ) (z:ℂ):ℂ :=
  (starRingEnd ℂ) (actualMagneticDirectional B f z 1)*actualMagneticDirectional B g z 1 +
  (starRingEnd ℂ) (actualMagneticDirectional B f z Complex.I)*actualMagneticDirectional B g z Complex.I

def actualMagneticEnergyDensity (B:ℝ) (f:ℂ→ℂ) (z:ℂ):ℝ :=
  ‖actualMagneticDirectional B f z 1‖^2 + ‖actualMagneticDirectional B f z Complex.I‖^2

theorem actual_magnetic_self (B:ℝ) (f:ℂ→ℂ) (z:ℂ):
    actualMagneticCross B f f z=(actualMagneticEnergyDensity B f z:ℂ):=by
  unfold actualMagneticCross actualMagneticEnergyDensity
  rw [Complex.conj_mul',Complex.conj_mul']
  push_cast
  ring

theorem actual_magnetic_dir_add (B:ℝ) (f:ℂ→ℂ) (z v w:ℂ):
    actualMagneticDirectional B f z (v+w)=
    actualMagneticDirectional B f z v+actualMagneticDirectional B f z w:=by
  unfold actualMagneticDirectional
  simp only [map_add,Complex.add_re,Complex.add_im]
  push_cast
  ring

theorem actual_magnetic_dir_smul (B:ℝ) (f:ℂ→ℂ) (z v:ℂ) (a:ℝ):
    actualMagneticDirectional B f z (a • v)=
    (a:ℂ)*actualMagneticDirectional B f z v:=by
  unfold actualMagneticDirectional
  rw [map_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  push_cast
  ring

theorem actual_complex_decompose (e:ℂ):e=e.re • (1:ℂ)+e.im • Complex.I:=by
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem actual_complex_rotate_decompose (e:ℂ):Complex.I*e=(-e.im) • (1:ℂ)+e.re • Complex.I:=by
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem actual_magnetic_dir_rotate1 (B:ℝ) (f:ℂ→ℂ) (z e:ℂ):
    actualMagneticDirectional B f z e=
      (e.re:ℂ)*actualMagneticDirectional B f z 1 +
      (e.im:ℂ)*actualMagneticDirectional B f z Complex.I:=by
  conv_lhs=>rw [actual_complex_decompose e]
  rw [actual_magnetic_dir_add,actual_magnetic_dir_smul,actual_magnetic_dir_smul]

theorem actual_magnetic_dir_rotate2 (B:ℝ) (f:ℂ→ℂ) (z e:ℂ):
    actualMagneticDirectional B f z (Complex.I*e)=
      -(e.im:ℂ)*actualMagneticDirectional B f z 1 +
      (e.re:ℂ)*actualMagneticDirectional B f z Complex.I:=by
  conv_lhs=>rw [actual_complex_rotate_decompose e]
  rw [actual_magnetic_dir_add,actual_magnetic_dir_smul,actual_magnetic_dir_smul]
  push_cast
  ring

theorem actual_unit_components (e:ℂ) (he:‖e‖=1):e.re^2+e.im^2=1:=by
  calc
    e.re^2+e.im^2=Complex.normSq e:=by rw [Complex.normSq_apply]; ring
    _=‖e‖^2:=(Complex.sq_norm e).symm
    _=1:=by rw [he]; norm_num

theorem actual_magnetic_cross_rotation (B:ℝ) (f g:ℂ→ℂ) (z e:ℂ) (he:‖e‖=1):
    actualMagneticCross B f g z =
      (starRingEnd ℂ) (actualMagneticDirectional B f z e)*actualMagneticDirectional B g z e +
      (starRingEnd ℂ) (actualMagneticDirectional B f z (Complex.I*e))*
        actualMagneticDirectional B g z (Complex.I*e):=by
  rw [actual_magnetic_dir_rotate1 B f z e,actual_magnetic_dir_rotate1 B g z e,
      actual_magnetic_dir_rotate2 B f z e,actual_magnetic_dir_rotate2 B g z e]
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal]
  have hunit:((e.re:ℂ)^2+(e.im:ℂ)^2)=1:=by exact_mod_cast actual_unit_components e he
  unfold actualMagneticCross
  symm
  calc
    _= ((e.re:ℂ)^2+(e.im:ℂ)^2)*
        ((starRingEnd ℂ) (actualMagneticDirectional B f z 1)*actualMagneticDirectional B g z 1 +
        (starRingEnd ℂ) (actualMagneticDirectional B f z Complex.I)*
          actualMagneticDirectional B g z Complex.I):=by ring
    _=_:=by rw [hunit,one_mul]

theorem actual_polar_gauge_radial (r θ:ℝ):
    (actualPolarPoint r θ).re*(actualRadialUnit θ).im -
      (actualPolarPoint r θ).im*(actualRadialUnit θ).re=0:=by
  unfold actualPolarPoint
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem actual_polar_gauge_tangent (r θ:ℝ):
    (actualPolarPoint r θ).re*(Complex.I*actualRadialUnit θ).im -
      (actualPolarPoint r θ).im*(Complex.I*actualRadialUnit θ).re=r:=by
  have h:=actual_unit_components (actualRadialUnit θ) (actual_radial_unit_norm θ)
  unfold actualPolarPoint
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,one_mul,sub_zero,zero_add,zero_sub]
  calc
    _=r*((actualRadialUnit θ).re^2+(actualRadialUnit θ).im^2):=by ring
    _=r:=by rw [h,mul_one]

theorem actual_magnetic_polar_radial (B:ℝ) (m:ℕ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    actualMagneticDirectional B (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)
      (actualRadialUnit θ)=-Complex.I * (d*actualAngularPhase (m:ℤ) θ):=by
  unfold actualMagneticDirectional
  rw [actual_polar_radial_differential m U r θ d hr hθ hU,actual_polar_gauge_radial]
  simp

theorem actual_magnetic_polar_tangent (B:ℝ) (m:ℕ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    actualMagneticDirectional B (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)
      (Complex.I*actualRadialUnit θ)=
      -(actualSlope B m r:ℂ)*U r*actualAngularPhase (m:ℤ) θ:=by
  unfold actualMagneticDirectional
  rw [actual_polar_tangential_differential m U r θ d hr hθ hU,
      actual_polar_gauge_tangent,actual_polar_point_mode m U r θ hr hθ]
  unfold actualSlope
  push_cast
  have hrc:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem actual_magnetic_polar_cross (B:ℝ) (m n:ℕ) (U V:ℝ→ℂ) (r θ:ℝ) (d e:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r) (hV:HasDerivAt V e r):
    actualMagneticCross B (actualPlaneMode (m:ℤ) U) (actualPlaneMode (n:ℤ) V) (actualPolarPoint r θ)=
      ((starRingEnd ℂ) d*e + ((actualSlope B m r:ℂ)*(actualSlope B n r:ℂ))*
        (starRingEnd ℂ) (U r)*V r)*actualAngularPhase ((n:ℤ)-(m:ℤ)) θ:=by
  rw [actual_magnetic_cross_rotation B _ _ _ (actualRadialUnit θ) (actual_radial_unit_norm θ),
      actual_magnetic_polar_radial B m U r θ d hr hθ hU,
      actual_magnetic_polar_radial B n V r θ e hr hθ hV,
      actual_magnetic_polar_tangent B m U r θ d hr hθ hU,
      actual_magnetic_polar_tangent B n V r θ e hr hθ hV]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  calc
    _=((starRingEnd ℂ) d*e + ((actualSlope B m r:ℂ)*(actualSlope B n r:ℂ))*
        (starRingEnd ℂ) (U r)*V r)*
      ((starRingEnd ℂ) (actualAngularPhase (m:ℤ) θ)*actualAngularPhase (n:ℤ) θ):=by
        ring_nf
        simp [Complex.I_sq]
    _=_:=by rw [actual_angular_phase_conj_mul]

#print axioms BaurAnnulus.actual_magnetic_self
#print axioms BaurAnnulus.actual_magnetic_dir_add
#print axioms BaurAnnulus.actual_magnetic_dir_smul
#print axioms BaurAnnulus.actual_complex_decompose
#print axioms BaurAnnulus.actual_complex_rotate_decompose
#print axioms BaurAnnulus.actual_magnetic_dir_rotate1
#print axioms BaurAnnulus.actual_magnetic_dir_rotate2
#print axioms BaurAnnulus.actual_unit_components
#print axioms BaurAnnulus.actual_magnetic_cross_rotation
#print axioms BaurAnnulus.actual_polar_gauge_radial
#print axioms BaurAnnulus.actual_polar_gauge_tangent
#print axioms BaurAnnulus.actual_magnetic_polar_radial
#print axioms BaurAnnulus.actual_magnetic_polar_tangent
#print axioms BaurAnnulus.actual_magnetic_polar_cross
end BaurAnnulus

