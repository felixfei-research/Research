import OMActualSignedResponse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory intervalIntegral
noncomputable section
namespace OMPlummer

def trialG (d r : ℝ) := r^2*(r^2+d^2)^(-(5/2):ℝ)
def trialGd (d r : ℝ) := 2*r*(r^2+d^2)^(-(5/2):ℝ)-5*r^3*(r^2+d^2)^(-(7/2):ℝ)
def trialGdd (d r : ℝ) :=
    2*(r^2+d^2)^(-(5/2):ℝ)-25*r^2*(r^2+d^2)^(-(7/2):ℝ)+35*r^4*(r^2+d^2)^(-(9/2):ℝ)

private theorem trial_pow_derivative (d r alpha : ℝ) (hd : d≠0) :
    HasDerivAt (fun x => (x^2+d^2)^alpha) (2*r*alpha*(r^2+d^2)^(alpha-1)) r := by
  have hp : 0<r^2+d^2 := by positivity
  have h := ((hasDerivAt_id r).pow 2).add_const (d^2)
  convert h.rpow_const (p:=alpha) (Or.inl hp.ne') using 1
  simp

/-- Actual derivative of the physical trial basis g_d(r). -/
theorem actual_trial_first_derivative (d r : ℝ) (hd : d≠0) :
    HasDerivAt (trialG d) (trialGd d r) r := by
  have h := ((hasDerivAt_id r).pow 2).mul (trial_pow_derivative d r (-(5/2)) hd)
  unfold trialG trialGd
  convert h using 1
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one,
      show -(5/2:ℝ)-1= -(7/2:ℝ) by ring]
  ring

/-- Actual second derivative and radial Laplacian of the same basis. -/
theorem actual_trial_second_derivative (d r : ℝ) (hd : d≠0) :
    HasDerivAt (trialGd d) (trialGdd d r) r := by
  have h1 := ((hasDerivAt_id r).const_mul 2).mul (trial_pow_derivative d r (-(5/2)) hd)
  have h2 := (((hasDerivAt_id r).pow 3).const_mul 5).mul (trial_pow_derivative d r (-(7/2)) hd)
  unfold trialGd trialGdd
  convert h1.sub h2 using 1
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,show (3:ℕ)-1=2 by decide,mul_one,
    show -(5/2:ℝ)-1= -(7/2:ℝ) by ring,show -(7/2:ℝ)-1= -(9/2:ℝ) by ring]
  ring

theorem actual_trial_degree_two_laplacian (d r : ℝ) (hd : d≠0) (hr : r≠0) :
    -trialGdd d r-2/r*trialGd d r+6/r^2*trialG d r =
      35*d^2*r^2*(r^2+d^2)^(-(9/2):ℝ) := by
  let s := r^2+d^2
  have hs : 0<s := by dsimp [s]; positivity
  have h1 : s^(-(5/2):ℝ)=s^(-(9/2):ℝ)*s^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    norm_num
  have h2 : s^(-(7/2):ℝ)=s^(-(9/2):ℝ)*s := by
    calc
      s^(-(7/2):ℝ)=s^((-(9/2):ℝ)+1) := by congr 1 <;> ring
      _=s^(-(9/2):ℝ)*s^((1:ℝ)) := Real.rpow_add hs _ _
      _=s^(-(9/2):ℝ)*s := by rw [Real.rpow_one]
  unfold trialGdd trialGd trialG
  change -(2*s^(-(5/2):ℝ)-25*r^2*s^(-(7/2):ℝ)+35*r^4*s^(-(9/2):ℝ)) -
      2/r*(2*r*s^(-(5/2):ℝ)-5*r^3*s^(-(7/2):ℝ))+6/r^2*(r^2*s^(-(5/2):ℝ)) =
      35*d^2*r^2*s^(-(9/2):ℝ)
  rw [h1,h2]
  dsimp [s]
  -- retain the common fractional power as one algebraic factor
  field_simp [hr]
  ring

#print axioms OMPlummer.actual_trial_first_derivative
#print axioms OMPlummer.actual_trial_second_derivative
#print axioms OMPlummer.actual_trial_degree_two_laplacian
end OMPlummer
