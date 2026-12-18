import LLLOscillator

open MeasureTheory Polynomial
namespace LLLCharge
noncomputable section

def P := GinibreWall.pN 1

theorem p_ladder {n : ℕ} (x : ℝ) :
    P (n+2) x = x*P (n+1) x - ((n+1 : ℕ) : ℝ)/2 * P n x := by
  let s := GinibreWall.sN 1
  have hs : 0<s := by dsimp [s,GinibreWall.sN]; positivity
  have hs2 : s^2=2 := by
    dsimp [s,GinibreWall.sN]
    simpa using Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  change s⁻¹^(n+2)*(GinibreWall.herm (n+2)).eval (s*x) =
    x*(s⁻¹^(n+1)*(GinibreWall.herm (n+1)).eval (s*x)) -
      (↑(n+1):ℝ)/2 * (s⁻¹^n*(GinibreWall.herm n).eval (s*x))
  rw [show GinibreWall.herm (n+2) =
    X*GinibreWall.herm (n+1) - derivative (GinibreWall.herm (n+1)) by rfl,
    GinibreWall.hermDer,eval_sub,eval_mul,eval_mul,eval_X,eval_C]
  rw [show s⁻¹^(n+2)=s⁻¹^n*(s⁻¹)^2 by rw [pow_add], pow_succ (s⁻¹) n]
  have E : s⁻¹*s = 1 := inv_mul_cancel₀ hs.ne'
  have H : s⁻¹^2 = 1/2 := by rw [inv_pow,hs2,one_div]
  rw [H]
  push_cast
  have E' : s/2 = s⁻¹ := by
    field_simp
    nlinarith
  linear_combination (s⁻¹^n*x*(GinibreWall.herm (n+1)).eval (s*x))*E'

theorem p_deriv (n : ℕ) (x : ℝ) : HasDerivAt (P (n+1))
    ((n+1 : ℕ) * P n x) x := by
  let s := GinibreWall.sN 1
  have hs : 0<s := by dsimp [s,GinibreWall.sN]; positivity
  have H := ((GinibreWall.herm (n+1)).hasDerivAt (s*x)).comp x
    ((hasDerivAt_id x).const_mul s)
  have H' := H.const_mul (s⁻¹^(n+1))
  rw [GinibreWall.hermDer,eval_mul,eval_C] at H'
  convert H' using 1
  rw [pow_succ]
  change (↑(n+1):ℝ)*(s⁻¹^n*(GinibreWall.herm n).eval (s*x)) = _
  field_simp
  push_cast
  ring

theorem unnormalised_osc_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => P (n+1) y * Real.exp (-y^2/2))
      ((((n+1 : ℕ) : ℝ) * P n x - x*P (n+1) x)*Real.exp (-x^2/2)) x := by
  have H := (((hasDerivAt_id x).pow 2).neg.div_const (2:ℝ)).exp
  convert (p_deriv n x).mul H using 1
  simp
  ring

#print axioms p_ladder
#print axioms unnormalised_osc_deriv
end
end LLLCharge
