import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

noncomputable section
namespace OMPlummer

def actionE (a b : ℝ) := a*b*(1+a*b)/(a+b)
def actionL2 (a b : ℝ) := 2*(1-a^2)*(1-b^2)/(a+b)
def actionQ (a b : ℝ) := (a^2+a*b+b^2-1)/(a+b)
def thirdRoot (a b : ℝ) := -(1+a*b)/(a+b)

/-- The literal turning-point cubic of the original response. -/
theorem actual_turning_factor (a b p : ℝ) (hs : a+b≠0) :
    2*(p-actionE a b)*(1-p^2)-actionL2 a b*p^2 =
    -2*(p-a)*(p-b)*(p-thirdRoot a b) := by
  unfold actionE actionL2 thirdRoot
  field_simp [hs]
  ring

theorem actual_populated_energy (a b : ℝ) (hs : a+b≠0) :
    actionE a b-actionL2 a b/2=actionQ a b := by
  unfold actionE actionL2 actionQ
  field_simp [hs]
  ring

theorem actual_weak_binding_bound (a b : ℝ) (ha : 0<a) (hb : 0<b) (hb1 : b≤1) :
    actionE a b≤a := by
  unfold actionE
  apply (div_le_iff₀ (by positivity : 0<a+b)).mpr
  have hsq : b^2≤1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]

def ea (a b : ℝ) := b*(1+2*a*b)/(a+b)-a*b*(1+a*b)/(a+b)^2
def eb (a b : ℝ) := ea b a
def qa (a b : ℝ) := ((2*a+b)*(a+b)-(a^2+a*b+b^2-1))/(a+b)^2
def qb (a b : ℝ) := qa b a
def actionJac (a b : ℝ) := (b-a)*((1+2*a*b)/(a+b)+(1+a*b)^2/(a+b)^3)

/-- Actual derivatives in each action chart; these are not arbitrary
unrelated Jacobian factors. -/
theorem actual_action_E_derivative_a (a b : ℝ) (hs : a+b≠0) :
    HasDerivAt (fun a => actionE a b) (ea a b) a := by
  have hnum := (((hasDerivAt_id a).mul_const b).mul
    (((hasDerivAt_id a).mul_const b).const_add 1))
  have hden := (hasDerivAt_id a).add_const b
  unfold actionE ea
  convert hnum.div hden hs using 1
  simp only [id_eq,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.div_apply,one_mul]
  field_simp [hs]
  ring

theorem actual_action_Q_derivative_a (a b : ℝ) (hs : a+b≠0) :
    HasDerivAt (fun a => actionQ a b) (qa a b) a := by
  have hnum := (((hasDerivAt_id a).pow 2).add ((hasDerivAt_id a).mul_const b)).add_const (b^2-1)
  have hden := (hasDerivAt_id a).add_const b
  unfold actionQ qa
  convert hnum.div hden hs using 1
  · ext x
    simp only [id_eq,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.div_apply]
    ring
  · simp
    ring

theorem actual_action_E_derivative_b (a b : ℝ) (hs : a+b≠0) :
    HasDerivAt (fun b => actionE a b) (eb a b) b := by
  have h := actual_action_E_derivative_a b a (by rwa [add_comm])
  convert h using 1
  ext x
  unfold actionE
  ring

theorem actual_action_Q_derivative_b (a b : ℝ) (hs : a+b≠0) :
    HasDerivAt (fun b => actionQ a b) (qb a b) b := by
  have h := actual_action_Q_derivative_a b a (by rwa [add_comm])
  convert h using 1
  ext x
  unfold actionQ
  ring

/-- Exact determinant of the original (e,q) pair, equal to the
positive action Jacobian in the manuscript (L dE dL). -/
theorem actual_action_jacobian (a b : ℝ) (hs : a+b≠0) :
    ea a b*qb a b-eb a b*qa a b=actionJac a b := by
  simp only [ea,eb,qa,qb,actionJac]
  rw [show b+a=a+b by ring]
  field_simp [hs]
  ring

theorem actual_action_jacobian_pos (a b : ℝ) (ha : 0<a) (hab : a<b) :
    0<actionJac a b := by
  unfold actionJac
  have hb : 0<b := ha.trans hab
  have hba : 0<b-a := sub_pos.mpr hab
  positivity

/-- Exact rationalized low/high chart differences, avoiding division
by a vanishing square root at the edge. -/
theorem actual_chart_rationalized (a b B : ℝ) (ha : a≠0) (hs : a+b≠0) (hB : a+B≠0) :
    actionQ a B-actionQ a a=(B-a)*(2*a*B+a^2+1)/(2*a*(a+B)) ∧
    actionQ a B-actionQ a b=(B-b)*(1+a*B+(a+B)*b)/((a+B)*(a+b)) := by
  constructor <;> unfold actionQ <;> field_simp [ha,hs,hB,show a+a≠0 by intro h; apply ha; linarith] <;> ring

/-- Algebraic cancellation of the singular angular derivative:
the real u,u₁ are the actual positive turning-point roots. -/
theorem actual_regular_angular_residual (p u u1 L : ℝ)
    (hp : -1<p) (hp1 : p<1) (hu : 0<u) (hu1 : 0<u1)
    (hroot : u1^2-u^2=2*(1-p)) :
    L/((1-p^2)*u)-L/(2*u1*(1-p)) =
    L*(1/(2*(1+p)*u)+1/(u1*u*(u+u1))) := by
  have hpm : 1-p≠0 := by linarith
  have hpp : 1+p≠0 := by linarith
  have hp2 : 1-p^2≠0 := by
    have hn : 0<1-p^2 := by nlinarith [mul_pos (show 0<1-p by linarith) (show 0<1+p by linarith)]
    exact hn.ne'
  have huS : u+u1≠0 := by positivity
  field_simp [hpm,hpp,hp2,hu.ne',hu1.ne',huS]
  ring_nf
  nlinarith only [congrArg (fun x : ℝ => L*x) hroot,
    congrArg (fun x : ℝ => L*p*x) hroot,
    congrArg (fun x : ℝ => L*p^2*x) hroot]

/-- The squared complex half-angle factor has the actual 1−p modulus
needed to remove the singular division; this is the algebraic numerator
in Eq.(singular), without endpoint inversion. -/
theorem actual_singular_numerator_modulus (a b c s p : ℝ)
    (ha : a≤1) (hb : b≤1) (hcs : c^2+s^2=1)
    (hp : p=b*c^2+a*s^2) :
    Complex.normSq ((Real.sqrt (1-b)*c:ℝ)+ (Real.sqrt (1-a)*s:ℝ)*Complex.I:ℂ) = 1-p := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  have hA := Real.sq_sqrt (sub_nonneg.mpr ha)
  have hB := Real.sq_sqrt (sub_nonneg.mpr hb)
  ring_nf
  nlinarith only [hcs,hp,congrArg (fun x : ℝ => c^2*x) hB,congrArg (fun x : ℝ => s^2*x) hA]

#print axioms OMPlummer.actual_turning_factor
#print axioms OMPlummer.actual_populated_energy
#print axioms OMPlummer.actual_weak_binding_bound
#print axioms OMPlummer.actual_action_E_derivative_a
#print axioms OMPlummer.actual_action_Q_derivative_a
#print axioms OMPlummer.actual_action_E_derivative_b
#print axioms OMPlummer.actual_action_Q_derivative_b
#print axioms OMPlummer.actual_action_jacobian
#print axioms OMPlummer.actual_action_jacobian_pos
#print axioms OMPlummer.actual_chart_rationalized
#print axioms OMPlummer.actual_regular_angular_residual
#print axioms OMPlummer.actual_singular_numerator_modulus
end OMPlummer
