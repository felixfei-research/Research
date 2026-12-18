import GinibreWall
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Polynomial
noncomputable section
namespace GinibreWall

/-- The exact differential equation of the monic polynomial used in
the published finite Gram calculation. -/
lemma hermite_ode_algebraic (k : ℕ) :
    derivative (derivative (herm k)) - X * derivative (herm k) +
      C (k : ℝ) * herm k = 0 := by
  cases k with
  | zero => simp [herm]
  | succ k =>
    rw [hermDer]
    have H : herm (k+1)=X*herm k-derivative (herm k) := rfl
    rw [H,derivative_mul,derivative_C]
    push_cast
    ring

def bulkChart (N y₀ v : ℝ) : ℝ := y₀+v/N
def bulkChartGaussian (N y₀ v : ℝ) : ℝ :=
  Real.exp (-N*(bulkChart N y₀ v)^2/2)
def bulkRawMode (N y₀ : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  (herm k).eval (sN N*bulkChart N y₀ v)*bulkChartGaussian N y₀ v

private lemma chart_hasDeriv (N y₀ v : ℝ) :
    HasDerivAt (bulkChart N y₀) N⁻¹ v := by
  change HasDerivAt (fun t=>y₀+t/N) N⁻¹ v
  simpa only [Pi.add_apply,id_eq,zero_add,one_div] using
    (hasDerivAt_const v y₀).add ((hasDerivAt_id v).div_const N)

private lemma gaussian_hasDeriv (N y₀ v : ℝ) (hN : 0<N) :
    HasDerivAt (bulkChartGaussian N y₀) (-bulkChart N y₀ v*bulkChartGaussian N y₀ v) v := by
  have D := ((((chart_hasDeriv N y₀ v).pow 2).const_mul (-N)).div_const 2).exp
  convert D using 1
  unfold bulkChartGaussian
  simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  field_simp

private lemma mode_poly_hasDeriv (N y₀ v : ℝ) (p : ℝ[X]) :
    HasDerivAt (fun w=>p.eval (sN N*bulkChart N y₀ w))
      (p.derivative.eval (sN N*bulkChart N y₀ v)*(sN N/N)) v := by
  simpa [Function.comp_def,div_eq_mul_inv] using
    (p.hasDerivAt (sN N*bulkChart N y₀ v)).comp v
      ((chart_hasDeriv N y₀ v).const_mul (sN N))

private lemma pgauss_hasDeriv (N y₀ v : ℝ) (hN : 0<N) (p : ℝ[X]) :
    HasDerivAt (fun w=>p.eval (sN N*bulkChart N y₀ w)*bulkChartGaussian N y₀ w)
      ((p.derivative.eval (sN N*bulkChart N y₀ v)*(sN N/N) -
         bulkChart N y₀ v*p.eval (sN N*bulkChart N y₀ v))*bulkChartGaussian N y₀ v) v := by
  convert (mode_poly_hasDeriv N y₀ v p).mul (gaussian_hasDeriv N y₀ v hN) using 1 <;> ring

/-- Actual spatial eigenfunction equation in the manuscript's microscopic
chart; this is not an assumption about abstract spectral projections. -/
theorem bulk_actual_mode_eigen_equation {N : ℝ} (hN : 0<N) (y₀ v : ℝ) (k : ℕ) :
    -deriv (deriv (bulkRawMode N y₀ k)) v + (bulkChart N y₀ v)^2*bulkRawMode N y₀ k v =
      ((2*(k:ℝ)+1)/N)*bulkRawMode N y₀ k v := by
  let p := herm k
  let A := sN N/N
  let F (q : ℝ[X]) (v : ℝ) := q.eval (sN N*bulkChart N y₀ v)*bulkChartGaussian N y₀ v
  let y := bulkChart N y₀ v
  have HD (q : ℝ[X]) (w : ℝ) : deriv (F q) w =
      A*F q.derivative w-bulkChart N y₀ w*F q w := by
    unfold F A
    rw [(pgauss_hasDeriv N y₀ w hN q).deriv]
    ring
  have HS (q : ℝ[X]) (w : ℝ) :
      HasDerivAt (F q) (A*F q.derivative w-bulkChart N y₀ w*F q w) w := by
    convert pgauss_hasDeriv N y₀ w hN q using 1
    unfold F A
    ring
  have Hf : deriv (bulkRawMode N y₀ k) =
      fun w=>A*F p.derivative w-bulkChart N y₀ w*F p w := funext (HD p)
  have Hdd := (((HS p.derivative v).const_mul A).sub ((chart_hasDeriv N y₀ v).mul (HS p v))).deriv
  change deriv (fun w=>A*F p.derivative w-bulkChart N y₀ w*F p w) v = _ at Hdd
  rw [Hf,Hdd]
  change -(A*(A*F p.derivative.derivative v-y*F p.derivative v)-
    (N⁻¹*F p v+y*(A*F p.derivative v-y*F p v))) + y^2*F p v =
      ((2*(k:ℝ)+1)/N)*F p v
  have E := congrArg (fun q : ℝ[X]=>q.eval (sN N*y)) (hermite_ode_algebraic k)
  change (p.derivative.derivative-X*p.derivative+C (k:ℝ)*p).eval (sN N*y) =
      (0:ℝ[X]).eval (sN N*y) at E
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_zero] at E
  have E' := congrArg (fun z : ℝ=>z*bulkChartGaussian N y₀ v) E
  have Er : F p.derivative.derivative v-sN N*y*F p.derivative v+(k:ℝ)*F p v=0 := by
    unfold F y at *
    linear_combination E'
  have Hs : (sN N)^2=2*N := Real.sq_sqrt (by positivity)
  have K : A*A=2/N := by dsimp [A]; field_simp; nlinarith only [Hs]
  have J : A*A*sN N=2*A := by rw [K]; dsimp [A]; ring
  -- Rewrite the coefficient products in the multiplied polynomial identity.
  have W : -(A*A)*F p.derivative.derivative v+2*A*y*F p.derivative v-
      (2/N)*(k:ℝ)*F p v=0 := by
    calc
      _ = -(A*A)*(F p.derivative.derivative v-sN N*y*F p.derivative v+(k:ℝ)*F p v) := by calc
          _ = -(A*A)*F p.derivative.derivative v+(2*A)*y*F p.derivative v-(2/N)*(k:ℝ)*F p v := by ring
          _ = _ := by rw [←J,←K]; ring
      _ = _ := by rw [Er,mul_zero]
  have I : ((2*(k:ℝ)+1)/N)=(2/N)*(k:ℝ)+N⁻¹ := by ring
  rw [I]
  linear_combination W

#print axioms bulk_actual_mode_eigen_equation
end GinibreWall
