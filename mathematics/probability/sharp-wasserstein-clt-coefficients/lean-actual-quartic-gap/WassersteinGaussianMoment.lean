import WassersteinQuarticMarginals
import Mathlib.Probability.Moments.MGFAnalytic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace HermiteGap

theorem iteratedDeriv_times_coordinate (f : ℝ→ℝ) (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv (n+1) (fun x => x*f x) =
      fun x => x*iteratedDeriv (n+1) f x + (n+1:ℕ)*iteratedDeriv n f x := by
  induction n with
  | zero =>
    funext x
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    simp only [zero_add,iteratedDeriv_one,iteratedDeriv_zero,Nat.cast_one,one_mul]
    have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have H := (hi.mul (hd x).hasDerivAt).deriv
    change deriv (fun t => t*f t) x = _ at H
    rw [H]
    ring
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    have H (k : ℕ) : Differentiable ℝ (iteratedDeriv k f) := by
      exact ContDiff.differentiable_iteratedDeriv k hf (by simp)
    funext x
    have hi : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hd := ((hi.mul (H (n+1) x).hasDerivAt).add
        ((H n x).hasDerivAt.const_mul ((n+1:ℕ):ℝ))).deriv
    change deriv (fun t => t*iteratedDeriv (n+1) f t+((n+1:ℕ):ℝ)*iteratedDeriv n f t) x = _ at hd
    rw [hd,←iteratedDeriv_succ,←iteratedDeriv_succ]
    push_cast
    ring

def stdMom (n : ℕ) : ℝ := ∫ x : ℝ,x^n ∂gaussianReal 0 1

theorem stdMom_recurrence (n : ℕ) : stdMom (n+2) = (n+1:ℕ)*stdMom n := by
  let F (x : ℝ) := Real.exp (x^2/2)
  have hF : ContDiff ℝ ⊤ F := by unfold F; fun_prop
  have hmgf : mgf (fun x : ℝ => x) (gaussianReal 0 1) = F := by
    rw [mgf_fun_id_gaussianReal]
    ext x; simp [F]
  have hi (n : ℕ) : stdMom n = iteratedDeriv n F 0 := by
    unfold stdMom
    rw [← hmgf, iteratedDeriv_mgf_zero (by simp)]
    rfl
  have hd : deriv F = fun x => x*F x := by
    funext x
    have hD : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      convert (((hasDerivAt_id x).pow 2).div_const 2) using 1
      simp
    simpa [F,mul_comm] using hD.exp.deriv
  rw [hi, hi, iteratedDeriv_succ', hd, iteratedDeriv_times_coordinate F hF]
  simp

@[simp] theorem stdMom_zero : stdMom 0 = 1 := by simp [stdMom]
@[simp] theorem stdMom_one : stdMom 1 = 0 := by simp [stdMom]


theorem integrable_std_power (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal 0 1) := by
  have hf : MemLp (fun x : ℝ => x) (n:ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  apply Integrable.mono' hf.integrable_norm_pow'
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^n) (gaussianReal 0 1))
  exact Filter.Eventually.of_forall (fun x => by rw [norm_pow])

theorem actual_hermite_fourth_scalar : (∫ x, hermiteScalar x^4 ∂gaussianReal 0 1)=60 := by
  have e (x : ℝ) : hermiteScalar x^4 = x^8-4*x^6+6*x^4-4*x^2+1 := by
    unfold hermiteScalar
    ring
  simp_rw [e]
  have h6 : Integrable (fun x : ℝ => 4*x^6) (gaussianReal 0 1) :=
    (integrable_std_power 6).const_mul 4
  have h4 : Integrable (fun x : ℝ => 6*x^4) (gaussianReal 0 1) :=
    (integrable_std_power 4).const_mul 6
  have h2 : Integrable (fun x : ℝ => 4*x^2) (gaussianReal 0 1) :=
    (integrable_std_power 2).const_mul 4
  have h86 : Integrable (fun x : ℝ => x^8-4*x^6) (gaussianReal 0 1) :=
    (integrable_std_power 8).sub h6
  have h864 : Integrable (fun x : ℝ => x^8-4*x^6+6*x^4) (gaussianReal 0 1) := h86.add h4
  have h8642 : Integrable (fun x : ℝ => x^8-4*x^6+6*x^4-4*x^2) (gaussianReal 0 1) := h864.sub h2
  rw [integral_add h8642 (integrable_const _),integral_sub h864 h2,integral_add h86 h4,
    integral_sub (integrable_std_power 8) h6]
  simp only [integral_const_mul]
  have a : stdMom 2 = 1 := by simpa using stdMom_recurrence 0
  have b : stdMom 4 = 3 := by simpa [a] using stdMom_recurrence 2
  have c : stdMom 6 = 15 := by have H := stdMom_recurrence 4; norm_num [b] at H; exact H
  have d : stdMom 8 = 105 := by have H := stdMom_recurrence 6; norm_num [c] at H; exact H
  change stdMom 8 - 4*stdMom 6 + 6*stdMom 4 - 4*stdMom 2 + _ = 60
  simp [a,b,c,d]
  norm_num

end HermiteGap
