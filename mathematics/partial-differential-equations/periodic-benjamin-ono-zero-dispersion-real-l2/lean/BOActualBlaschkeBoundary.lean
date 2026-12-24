import BOActualBlaschkeCompressionGeometry
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Literal disk automorphism and its boundary Poisson derivative:
the exact pointwise identities used in the manuscript's Eq. (4).
There is no assumed boundary Jacobian formula in these lemmas. -/
set_option maxHeartbeats 2000000
noncomputable section
open Complex
open scoped ComplexConjugate
namespace BOActual

def actualBlaschkeValue (a z:ℂ):ℂ:=(z-a)/(1-conj a*z)
def actualBlaschkeDerivative (a z:ℂ):ℂ:=(1-a*conj a)/(1-conj a*z)^2
def actualPoissonBoundary (a z:ℂ):ℝ:=(1-‖a‖^2)/‖1-conj a*z‖^2

theorem actual_blaschke_boundary_denominator_ne (a z:ℂ) (ha:‖a‖<1) (hz:‖z‖=1):
    1-conj a*z≠0 := by
  intro h
  have h':conj a*z=1:=by linear_combination -h
  have hn:=congrArg norm h'
  rw [norm_mul,Complex.norm_conj,hz,mul_one,norm_one] at hn
  linarith

theorem actual_blaschke_boundary_norm (a z:ℂ) (ha:‖a‖<1) (hz:‖z‖=1):
    ‖actualBlaschkeValue a z‖=1 := by
  have hDen:=actual_blaschke_boundary_denominator_ne a z ha hz
  have hZ:z*conj z=1:=by rw [Complex.mul_conj',hz];norm_num
  have hZa:‖z-a‖^2=‖1-conj a*z‖^2:=by
    have h1:(z-a)*conj (z-a)=(1-conj a*z)*conj (1-conj a*z):=by
      simp only [map_sub,map_one,map_mul,Complex.conj_conj]
      linear_combination (1-a*conj a)*hZ
    rw [Complex.mul_conj',Complex.mul_conj'] at h1
    exact_mod_cast h1
  have hEq:‖z-a‖=‖1-conj a*z‖:=by
    nlinarith [norm_nonneg (z-a),norm_nonneg (1-conj a*z)]
  unfold actualBlaschkeValue
  rw [norm_div,hEq,div_self (norm_ne_zero_iff.mpr hDen)]

theorem actual_blaschke_hasDerivAt (a z:ℂ) (hDen:1-conj a*z≠0):
    HasDerivAt (actualBlaschkeValue a) (actualBlaschkeDerivative a z) z := by
  have h1:HasDerivAt (fun t:ℂ=>t-a) 1 z:=by simpa using (hasDerivAt_id z).sub_const a
  have h2:HasDerivAt (fun t:ℂ=>1-conj a*t) (-conj a) z:=by
    simpa using (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (conj a))
  have h:=h1.div h2 hDen
  convert h using 1
  unfold actualBlaschkeDerivative
  ring

theorem actual_blaschke_poisson_boundary_identity (a z:ℂ) (ha:‖a‖<1) (hz:‖z‖=1):
    conj (actualBlaschkeValue a z)*z*actualBlaschkeDerivative a z=(actualPoissonBoundary a z:ℂ) := by
  have hZ:z*conj z=1:=by rw [Complex.mul_conj',hz];norm_num
  have hDen:=actual_blaschke_boundary_denominator_ne a z ha hz
  have hDen':1-a*conj z≠0:=by
    intro h
    apply hDen
    have h':=congrArg conj h
    simpa only [map_sub,map_one,map_mul,map_zero,Complex.conj_conj] using h'
  have hP:0<‖1-conj a*z‖:=norm_pos_iff.mpr hDen
  have hNorm:(‖1-conj a*z‖^2:ℂ)=(1-conj a*z)*(1-a*conj z):=by
    have h:=Complex.mul_conj' (1-conj a*z)
    simpa only [map_sub,map_one,map_mul,Complex.conj_conj,Complex.ofReal_pow] using h.symm
  unfold actualBlaschkeValue actualBlaschkeDerivative actualPoissonBoundary
  push_cast
  rw [hNorm,←Complex.mul_conj' a]
  simp only [map_div₀,map_sub,map_one,map_mul,Complex.conj_conj]
  have hProd:(conj z-conj a)*z=1-conj a*z:=by linear_combination hZ
  rw [div_mul_eq_mul_div,hProd]
  field_simp [hDen,hDen']
  <;> ring

theorem actual_poisson_boundary_positive (a z:ℂ) (ha:‖a‖<1) (hz:‖z‖=1):
    0<actualPoissonBoundary a z := by
  unfold actualPoissonBoundary
  apply div_pos (by nlinarith [norm_nonneg a])
  exact sq_pos_of_pos (norm_pos_iff.mpr (actual_blaschke_boundary_denominator_ne a z ha hz))

#print axioms BOActual.actual_blaschke_boundary_denominator_ne
#print axioms BOActual.actual_blaschke_boundary_norm
#print axioms BOActual.actual_blaschke_hasDerivAt
#print axioms BOActual.actual_blaschke_poisson_boundary_identity
#print axioms BOActual.actual_poisson_boundary_positive
end BOActual
