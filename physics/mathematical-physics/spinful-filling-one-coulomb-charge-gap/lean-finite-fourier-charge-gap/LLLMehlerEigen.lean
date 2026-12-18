import GinibreWall

open MeasureTheory Polynomial
namespace LLLCharge
noncomputable section

def GaussianPolyIntegral (p : ℝ[X]) : ℝ := ∫ x, p.eval x * GinibreWall.g x

theorem GP_add (p q : ℝ[X]) :
    GaussianPolyIntegral (p+q) = GaussianPolyIntegral p + GaussianPolyIntegral q := by
  unfold GaussianPolyIntegral
  simp_rw [eval_add,add_mul]
  exact integral_add (GinibreWall.intPolyGauss p) (GinibreWall.intPolyGauss q)

theorem GP_C_mul (a : ℝ) (p : ℝ[X]) :
    GaussianPolyIntegral (C a*p)=a*GaussianPolyIntegral p := by
  unfold GaussianPolyIntegral
  simp_rw [eval_mul,eval_C,mul_assoc,integral_const_mul]

theorem GP_sub (p q : ℝ[X]) :
    GaussianPolyIntegral (p-q) = GaussianPolyIntegral p - GaussianPolyIntegral q := by
  unfold GaussianPolyIntegral
  simp_rw [eval_sub,sub_mul]
  exact integral_sub (GinibreWall.intPolyGauss p) (GinibreWall.intPolyGauss q)

theorem GP_stein (p : ℝ[X]) :
    GaussianPolyIntegral (X*p) = GaussianPolyIntegral (derivative p) := by
  have H := GinibreWall.ip_succ 0 p
  simpa [GinibreWall.ip, GinibreWall.herm, GaussianPolyIntegral] using H

def affPoly (a b : ℝ) : ℝ[X] := C a + C b * X

theorem GP_aff_mul (a b : ℝ) (p : ℝ[X]) :
    GaussianPolyIntegral ((X*p).comp (affPoly a b)) =
      a*GaussianPolyIntegral (p.comp (affPoly a b)) +
        b^2*GaussianPolyIntegral ((derivative p).comp (affPoly a b)) := by
  have H : derivative (p.comp (affPoly a b)) = C b * (derivative p).comp (affPoly a b) := by
    rw [derivative_comp]
    have E : derivative (affPoly a b) = C b := by simp [affPoly, derivative_mul]
    rw [E,mul_comm]
  rw [mul_comp, X_comp]
  conv_lhs => rw [show affPoly a b * p.comp (affPoly a b) =
    C a * p.comp (affPoly a b) + C b * (X * p.comp (affPoly a b)) by
    unfold affPoly; ring]
  rw [GP_add,GP_C_mul,GP_C_mul,GP_stein,H,GP_C_mul]
  ring

/-- The Mehler Gaussian transition has the exact cross-index Hermite
eigenvalue r^n, proved by Gaussian integration by parts, not an
assumed Mehler series. -/
theorem actual_mehler_hermite_eigen (r b x : ℝ) (hb : b^2=1-r^2) (n : ℕ) :
    GaussianPolyIntegral ((GinibreWall.herm n).comp (affPoly (r*x) b)) =
      r^n*(GinibreWall.herm n).eval x*GaussianPolyIntegral 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [GinibreWall.herm]
    | succ n =>
      rw [show GinibreWall.herm (n+1) = X*GinibreWall.herm n-derivative (GinibreWall.herm n) by rfl,
        sub_comp,GP_sub,GP_aff_mul,ih n (Nat.lt_succ_self n)]
      have H : GaussianPolyIntegral ((derivative (GinibreWall.herm n)).comp (affPoly (r*x) b)) * r^2 =
        r^(n+1)*(derivative (GinibreWall.herm n)).eval x*GaussianPolyIntegral 1 := by
        cases n with
        | zero => simp [GinibreWall.herm, GaussianPolyIntegral]
        | succ m =>
          rw [GinibreWall.hermDer, mul_comp, C_comp, GP_C_mul, ih m (by omega),eval_mul,eval_C]
          ring
      rw [hb]
      simp only [eval_sub, eval_mul, eval_X]
      linear_combination -H

#print axioms actual_mehler_hermite_eigen
end
end LLLCharge
