import GinibreWall
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Polynomial
namespace LLLCharge
noncomputable section

def gc (y : ℝ) : ℂ := (GinibreWall.g y : ℂ)

theorem cpoly_integrable (p : ℂ[X]) :
    Integrable (fun y : ℝ => p.eval (y : ℂ) * gc y) := by
  simp_rw [eval_eq_sum, Polynomial.sum, Finset.sum_mul]
  apply integrable_finset_sum
  intro n _
  have HG : Integrable (fun y : ℝ => (y^n * GinibreWall.g y : ℝ)) := by
    simpa only [eval_pow,eval_X] using GinibreWall.intPolyGauss (X^n)
  have HGC : Integrable (fun y : ℝ => ((y^n * GinibreWall.g y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp HG
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow, gc,mul_assoc] using
    HGC.const_mul (p.coeff n)

def GC (p : ℂ[X]) : ℂ := ∫ y : ℝ, p.eval (y : ℂ) * gc y

theorem GC_add (p q : ℂ[X]) : GC (p+q) = GC p + GC q := by
  unfold GC
  simp_rw [eval_add,add_mul]
  exact integral_add (cpoly_integrable p) (cpoly_integrable q)

theorem GC_sub (p q : ℂ[X]) : GC (p-q) = GC p - GC q := by
  unfold GC
  simp_rw [eval_sub,sub_mul]
  exact integral_sub (cpoly_integrable p) (cpoly_integrable q)

theorem GC_C_mul (a : ℂ) (p : ℂ[X]) : GC (C a * p) = a*GC p := by
  simp_rw [GC,eval_mul,eval_C,mul_assoc,integral_const_mul]

theorem GC_stein (p : ℂ[X]) : GC (X*p) = GC (derivative p) := by
  have h (x : ℝ) : HasDerivAt gc (-(x : ℂ)*gc x) x := by
    simpa [gc] using (GinibreWall.dg x).ofReal_comp
  have hu (x : ℝ) : HasDerivAt (fun y : ℝ => p.eval (y : ℂ))
      ((derivative p).eval (x : ℂ)) x := (p.hasDerivAt (x : ℂ)).comp_ofReal
  have H := integral_mul_deriv_eq_deriv_mul_of_integrable hu h
    (by
      convert (cpoly_integrable (X*p)).neg using 1
      funext y
      simp only [Pi.mul_apply,Pi.neg_apply,eval_mul,eval_X]
      ring)
    (cpoly_integrable (derivative p)) (cpoly_integrable p)
  unfold GC
  rw [← neg_inj]
  convert H using 1
  rw [← integral_neg]
  congr 1
  funext y
  simp only [eval_mul,eval_X]
  ring

def affC (a b : ℂ) : ℂ[X] := C a+C b*X

theorem GC_aff_mul (a b : ℂ) (p : ℂ[X]) :
    GC ((X*p).comp (affC a b)) = a*GC (p.comp (affC a b)) +
      b^2*GC ((derivative p).comp (affC a b)) := by
  have H : derivative (p.comp (affC a b)) = C b * (derivative p).comp (affC a b) := by
    rw [derivative_comp]
    have E : derivative (affC a b) = C b := by simp [affC,derivative_mul]
    rw [E,mul_comm]
  rw [mul_comp,X_comp]
  conv_lhs => rw [show affC a b * p.comp (affC a b) =
    C a * p.comp (affC a b) + C b * (X * p.comp (affC a b)) by unfold affC; ring]
  rw [GC_add,GC_C_mul,GC_C_mul,GC_stein,H,GC_C_mul]
  ring

/-- Complex Gaussian moments genuinely give the probabilists' Hermite
polynomials. Multiplication by I changes the sign of the Stein term. -/
theorem actual_hermite_complex_moments (x : ℝ) (n : ℕ) :
    GC ((affC (x : ℂ) Complex.I)^n) =
      (↑((GinibreWall.herm n).eval x) : ℂ) * GC 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [GinibreWall.herm]
    | succ n =>
      rw [show (affC (x : ℂ) Complex.I)^(n+1) =
        (X * X^n).comp (affC (x : ℂ) Complex.I) by simp [mul_comp,pow_comp,pow_succ,mul_comm],
        GC_aff_mul, pow_comp, X_comp, ih n (Nat.lt_succ_self n), Complex.I_sq]
      have E : GC ((derivative ((X : ℂ[X])^n)).comp (affC (x : ℂ) Complex.I)) =
          (↑((derivative (GinibreWall.herm n)).eval x) : ℂ) * GC 1 := by
        cases n with
        | zero => simp [GinibreWall.herm,GC]
        | succ k =>
          rw [derivative_X_pow, mul_comp, C_comp, pow_comp, X_comp]
          rw [GC_C_mul,Nat.add_sub_cancel,ih k (by omega),GinibreWall.hermDer,eval_mul,eval_C]
          push_cast
          ring
      rw [E,show GinibreWall.herm (n+1) =
        X*GinibreWall.herm n-derivative (GinibreWall.herm n) by rfl]
      simp only [eval_sub,eval_mul,eval_X]
      push_cast
      ring

#print axioms actual_hermite_complex_moments
end
end LLLCharge
