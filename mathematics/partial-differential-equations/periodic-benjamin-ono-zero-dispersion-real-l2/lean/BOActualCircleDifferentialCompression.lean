import BOActualToeplitzCoreContinuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! The actual boundary circle differential expression D=-i d/dt.
Proof of the exact pointwise Blaschke compression
conj(b_a) D(b_a f)=Df+P_a f and actual Toeplitz quadratic pair
invariance for unimodular boundary multipliers. -/
set_option maxHeartbeats 2100000
noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace BOActual

def actualCirclePoint (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*I)
def actualCircleBlaschke (a:ℂ) (t:ℝ):ℂ:=actualBlaschkeValue a (actualCirclePoint t)
def actualCirclePoisson (a:ℂ) (t:ℝ):ℝ:=actualPoissonBoundary a (actualCirclePoint t)
def actualCircleD (f:ℝ→ℂ) (t:ℝ):ℂ:= -I*deriv f t

theorem actual_circle_point_norm (t:ℝ):‖actualCirclePoint t‖=1:=by
  simp [actualCirclePoint,Complex.norm_exp,Complex.mul_re]

theorem actual_circle_blaschke_derivative (a:ℂ) (ha:‖a‖<1) (t:ℝ):
    HasDerivAt (actualCircleBlaschke a)
      (actualBlaschkeDerivative a (actualCirclePoint t)*(actualCirclePoint t*I)) t := by
  let G(z:ℂ):ℂ:=Complex.exp (z*I)
  have hg:HasDerivAt G (actualCirclePoint t*I) (t:ℂ):=by
    simpa only [G,actualCirclePoint,Function.comp_def,id_eq,one_mul] using
      (Complex.hasDerivAt_exp ((t:ℂ)*I)).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const I)
  have hB:=actual_blaschke_hasDerivAt a (actualCirclePoint t)
    (actual_blaschke_boundary_denominator_ne a (actualCirclePoint t) ha (actual_circle_point_norm t))
  exact (hB.comp (t:ℂ) hg).comp_ofReal

theorem actual_circle_blaschke_D (a:ℂ) (ha:‖a‖<1) (t:ℝ):
    conj (actualCircleBlaschke a t)*actualCircleD (actualCircleBlaschke a) t=
      (actualCirclePoisson a t:ℂ) := by
  unfold actualCircleD
  rw [(actual_circle_blaschke_derivative a ha t).deriv]
  have he:=actual_blaschke_poisson_boundary_identity a (actualCirclePoint t) ha (actual_circle_point_norm t)
  unfold actualCircleBlaschke actualCirclePoisson
  calc
    _=conj (actualBlaschkeValue a (actualCirclePoint t))*actualCirclePoint t*
      actualBlaschkeDerivative a (actualCirclePoint t):=by
      linear_combination
        -(conj (actualBlaschkeValue a (actualCirclePoint t))*actualCirclePoint t*
          actualBlaschkeDerivative a (actualCirclePoint t))*Complex.I_sq
    _=_:=he

theorem actual_circle_blaschke_unit (a:ℂ) (ha:‖a‖<1) (t:ℝ):
    conj (actualCircleBlaschke a t)*actualCircleBlaschke a t=1 := by
  unfold actualCircleBlaschke
  rw [Complex.conj_mul',actual_blaschke_boundary_norm a (actualCirclePoint t) ha (actual_circle_point_norm t)]
  norm_num

theorem actual_circle_D_blaschke_compression (a:ℂ) (ha:‖a‖<1) (f:ℝ→ℂ) (t:ℝ)
    (hf:DifferentiableAt ℝ f t):
    conj (actualCircleBlaschke a t)*actualCircleD (fun s=>actualCircleBlaschke a s*f s) t=
      actualCircleD f t+(actualCirclePoisson a t:ℂ)*f t := by
  let b:=actualCircleBlaschke a
  have hb:=(actual_circle_blaschke_derivative a ha t)
  have hDb:=actual_circle_blaschke_D a ha t
  have hU:=actual_circle_blaschke_unit a ha t
  have hp:HasDerivAt (fun s=>b s*f s) (deriv b t*f t+b t*deriv f t) t:=by
    have hb':HasDerivAt b (deriv b t) t:=by
      change HasDerivAt (actualCircleBlaschke a) (deriv (actualCircleBlaschke a) t) t
      rw [hb.deriv]
      exact hb
    exact hb'.mul hf.hasDerivAt
  unfold actualCircleD at *
  rw [hp.deriv]
  change conj (b t)*(-I*(deriv b t*f t+b t*deriv f t))=
    -I*deriv f t+(actualCirclePoisson a t:ℂ)*f t
  change conj (b t)*(-I*deriv b t)=(actualCirclePoisson a t:ℂ) at hDb
  change conj (b t)*b t=1 at hU
  calc
    _=(conj (b t)*b t)*(-I*deriv f t)+(conj (b t)*(-I*deriv b t))*f t:=by ring
    _=_:=by rw [hU,hDb,one_mul]

theorem actual_circle_toeplitz_unimodular_pair (μ:Measure ℝ) (a:ℂ) (ha:‖a‖<1)
    (φ:ℝ→ℂ) (f g:ℝ→ℂ):
    (∫ t,conj (actualCircleBlaschke a t*g t)*(φ t*(actualCircleBlaschke a t*f t)) ∂μ)=
      ∫ t,conj (g t)*(φ t*f t) ∂μ := by
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    change conj (actualCircleBlaschke a t*g t)*(φ t*(actualCircleBlaschke a t*f t))=conj (g t)*(φ t*f t)
    rw [map_mul]
    calc
      _=(conj (actualCircleBlaschke a t)*actualCircleBlaschke a t)*(conj (g t)*(φ t*f t)):=by ring
      _=_:=by rw [actual_circle_blaschke_unit a ha t,one_mul]

#print axioms BOActual.actual_circle_point_norm
#print axioms BOActual.actual_circle_blaschke_derivative
#print axioms BOActual.actual_circle_blaschke_D
#print axioms BOActual.actual_circle_blaschke_unit
#print axioms BOActual.actual_circle_D_blaschke_compression
#print axioms BOActual.actual_circle_toeplitz_unimodular_pair
end BOActual
