import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-
#19: the physical zero alias for the growing Hermite Gram matrix.
Standalone zero-mode stream. The Hermite recursion and normalization below
are copied verbatim from the literal normalized Mehler source; none of its
spectral expansion is imported. No orthogonality or completeness is assumed.
Source only, UNCOMPILED.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open MeasureTheory Polynomial
open scoped Real Polynomial
noncomputable section

namespace LLLLiteralHermiteMehler

/-- Exactly the physicists' recursion in the frozen finite polar packet. -/
def herm : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2*x
  | n+2, x => 2*x*herm (n+1) x - 2*((n:ℝ)+1)*herm n x

/-- Exactly the normalized column function in the frozen finite polar packet. -/
def osc (n : ℕ) (x : ℝ) : ℝ :=
  herm n x * Real.exp (-(x^2)/2) /
    (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt ((2:ℝ)^n*(n.factorial:ℝ)))

end LLLLiteralHermiteMehler

namespace LLLNormalizedHermiteOrigin

abbrev H := LLLLiteralHermiteMehler.herm
abbrev osc := LLLLiteralHermiteMehler.osc

private def physPoly : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n+2 => C 2 * X * physPoly (n+1) - C (2*((n:ℝ)+1))*physPoly n

private lemma eval_physPoly : ∀ (n : ℕ) (x : ℝ), (physPoly n).eval x = H n x
  | 0, x => by simp [physPoly, LLLLiteralHermiteMehler.herm]
  | 1, x => by simp [physPoly, LLLLiteralHermiteMehler.herm]
  | n+2, x => by simp only [physPoly, LLLLiteralHermiteMehler.herm,
      eval_sub, eval_mul, eval_C, eval_X, eval_physPoly (n+1) x, eval_physPoly n x]

private lemma H_succ (n : ℕ) (x : ℝ) :
    H (n+1) x = 2*x*H n x - 2*(n:ℝ)*H (n-1) x := by
  cases n with
  | zero => simp [LLLLiteralHermiteMehler.herm]
  | succ m =>
    change H (m+2) x = 2*x*H (m+1) x - 2*((m+1:ℕ):ℝ)*H ((m+1)-1) x
    simp only [LLLLiteralHermiteMehler.herm, Nat.cast_add, Nat.cast_one,
      show m+1-1=m by omega]

/-- The derivative of the exact physicists' Hermite recursion. -/
private lemma H_deriv : ∀ (n : ℕ) (x : ℝ), HasDerivAt (H n) (2*(n:ℝ)*H (n-1) x) x
  | 0, x => by
    simpa [LLLLiteralHermiteMehler.herm] using hasDerivAt_const x (c:=(1:ℝ))
  | 1, x => by
    simpa [LLLLiteralHermiteMehler.herm] using (hasDerivAt_id x).const_mul (2:ℝ)
  | n+2, x => by
    have h₁ := ((hasDerivAt_id x).const_mul (2:ℝ)).mul (H_deriv (n+1) x)
    have h₂ := (H_deriv n x).const_mul (2*((n:ℝ)+1))
    have hh := h₁.sub h₂
    have f : H (n+2) = fun t : ℝ =>
        (2*id t)*H (n+1) t - (2*((n:ℝ)+1))*H n t := by
      funext t
      simp only [id_eq, LLLLiteralHermiteMehler.herm]
    rw [f]
    convert hh using 1
    simp only [id_eq, mul_one, Nat.cast_add, Nat.cast_one,
      show ((2:ℕ):ℝ) = 2 by norm_num,
      show n+1-1=n by omega, show n+2-1=n+1 by omega]
    simp only [H_succ n x]
    ring

private def g (x : ℝ) : ℝ := Real.exp (-(x^2))

private lemma g_deriv (x : ℝ) : HasDerivAt g (-(2*x)*g x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y^2)) (-(2*x)) x := by
    convert ((hasDerivAt_id x).pow 2).neg using 1 <;> simp <;> ring
  convert h.exp using 1 <;> simp only [g] <;> ring

private lemma H_gaussian_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => H n y*g y) (-(H (n+1) x*g x)) x := by
  convert (H_deriv n x).mul (g_deriv x) using 1
  rw [H_succ]
  ring

private lemma abs_mono_integrable (n : ℕ) :
    Integrable (fun x : ℝ => |x|^n*g x) := by
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hs : (-1:ℝ) < (n:ℝ) := by linarith
  have t := (integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=(n:ℝ))
    (by norm_num) hs).norm
  simpa only [g, Real.rpow_natCast, neg_one_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _)] using t

private lemma mono_integrable (n : ℕ) : Integrable (fun x : ℝ => x^n*g x) := by
  refine (abs_mono_integrable n).mono' ?_ ?_
  · exact (show Continuous (fun x : ℝ => x^n*g x) from by unfold g; fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, g, abs_of_pos (Real.exp_pos _), le_rfl]

private lemma polynomial_gaussian_integrable (P : ℝ[X]) :
    Integrable (fun x : ℝ => P.eval x*g x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add, add_mul, Pi.add_apply] using hP.add hQ
  | monomial n c =>
    simpa only [Polynomial.eval_monomial, mul_assoc] using (mono_integrable n).const_mul c

private lemma H_pair_integrable (j k : ℕ) :
    Integrable (fun x : ℝ => H j x*H k x*g x) := by
  simpa only [Polynomial.eval_mul, eval_physPoly] using
    polynomial_gaussian_integrable (physPoly j*physPoly k)

def rawPair (j k : ℕ) : ℝ := ∫ x : ℝ, H j x*H k x*g x

private lemma rawPair_comm (j k : ℕ) : rawPair j k = rawPair k j := by
  unfold rawPair
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- True full-line IBP, with both derivative integrands and product actually
integrable, not an assumed Hermite orthogonality relation. -/
private lemma rawPair_step (j k : ℕ) :
    rawPair (j+1) k = (2*(k:ℝ))*rawPair j (k-1) := by
  let U : ℝ → ℝ := H k
  let V : ℝ → ℝ := fun x => H j x*g x
  let U' : ℝ → ℝ := fun x => (2*(k:ℝ))*H (k-1) x
  let V' : ℝ → ℝ := fun x => -(H (j+1) x*g x)
  have eL : U*V' = fun x => -(H (j+1) x*H k x*g x) := by
    funext x
    simp only [U,V',Pi.mul_apply]
    ring
  have eR : U'*V = fun x => (2*(k:ℝ))*(H j x*H (k-1) x*g x) := by
    funext x
    simp only [U',V,Pi.mul_apply]
    ring
  have eUV : U*V = fun x => H j x*H k x*g x := by
    funext x
    simp only [U,V,Pi.mul_apply]
    ring
  have hL : Integrable (U*V') := by rw [eL]; exact (H_pair_integrable (j+1) k).neg
  have hR : Integrable (U'*V) := by rw [eR]; exact (H_pair_integrable j (k-1)).const_mul _
  have hUV : Integrable (U*V) := by rw [eUV]; exact H_pair_integrable j k
  have hu (x : ℝ) : HasDerivAt U (U' x) x := H_deriv k x
  have hv (x : ℝ) : HasDerivAt V (V' x) x := H_gaussian_deriv j x
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv hL hR hUV
  change (∫ x : ℝ, (U*V') x) = -(∫ x : ℝ, (U'*V) x) at h
  rw [eL,eR,integral_neg,integral_const_mul] at h
  exact neg_injective h

private lemma rawPair_zero : rawPair 0 0 = Real.sqrt Real.pi := by
  unfold rawPair
  simp only [LLLLiteralHermiteMehler.herm, one_mul]
  simpa only [g, neg_one_mul,div_one] using integral_gaussian (1:ℝ)

private lemma rawPair_succ_zero (j : ℕ) : rawPair (j+1) 0 = 0 := by
  rw [rawPair_step]
  simp

/-- Exact unnormalized orthogonality with the physicists' factors 2^j j!. -/
theorem raw_hermite_gram (j k : ℕ) :
    rawPair j k =
      if j=k then Real.sqrt Real.pi*((2:ℝ)^j*(j.factorial:ℝ)) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simpa using rawPair_zero
    | succ k => rw [rawPair_comm,rawPair_succ_zero]; simp
  | succ j ih =>
    cases k with
    | zero =>
      calc
        rawPair (j+1) 0 = 0 := rawPair_succ_zero j
        _ = _ := by simp
    | succ k =>
      change rawPair (j+1) (k+1) =
        if j+1 = k+1 then
          Real.sqrt Real.pi*((2:ℝ)^(j+1)*((j+1).factorial:ℝ)) else 0
      have hs : k+1-1 = k := by omega
      have hstep : rawPair (j+1) (k+1) = (2*((k+1:ℕ):ℝ))*rawPair j k := by
        simpa only [hs] using (rawPair_step j (k+1))
      rw [hstep, ih k]
      by_cases h : j=k
      · subst k
        simp only [if_true, if_pos rfl]
        have hf : (j+1).factorial = (j+1)*j.factorial := Nat.factorial_succ j
        rw [hf, Nat.cast_mul, pow_succ]
        ring
      · have h' : j+1 ≠ k+1 := by omega
        rw [if_neg h, if_neg h', mul_zero]

private def N (j : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt Real.pi)*Real.sqrt ((2:ℝ)^j*(j.factorial:ℝ))

private lemma N_pos (j : ℕ) : 0 < N j := by
  unfold N
  have hj : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  exact mul_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.sqrt_pos.mpr (mul_pos (pow_pos (by norm_num) _) hj))

private lemma N_square (j : ℕ) :
    N j^2 = Real.sqrt Real.pi*((2:ℝ)^j*(j.factorial:ℝ)) := by
  unfold N
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private lemma osc_pair (j k : ℕ) (x : ℝ) :
    osc j x*osc k x = (N j*N k)⁻¹*(H j x*H k x*g x) := by
  have hg : Real.exp (-(x^2)/2)*Real.exp (-(x^2)/2)=g x := by
    unfold g
    rw [← Real.exp_add]
    congr 1
    ring
  change (H j x*Real.exp (-(x^2)/2)/N j)*
    (H k x*Real.exp (-(x^2)/2)/N k) = _
  rw [← hg]
  field_simp [(N_pos j).ne',(N_pos k).ne'] <;> ring

/-- The actual physical zero-displacement, zero-frequency Gram term. -/
theorem normalized_hermite_zero_alias (j k : ℕ) :
    (∫ x : ℝ, osc j x*osc k x) = if j=k then (1:ℝ) else 0 := by
  simp_rw [osc_pair]
  rw [integral_const_mul]
  change (N j*N k)⁻¹*rawPair j k = _
  rw [raw_hermite_gram]
  by_cases he : j=k
  · subst k
    simp only [if_pos rfl]
    rw [← pow_two (N j), ← N_square j]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (N_pos j).ne')
  · rw [if_neg he,if_neg he,mul_zero]

/-- Complex form directly matching the earlier angular midpoint overlap at
ξ=v=0, without importing any unverified summation layer. -/
theorem physical_zero_angular_mode (j k : ℕ) :
    (∫ x : ℝ, Complex.ofReal (osc j (x-(0:ℝ)/2)*osc k (x+(0:ℝ)/2))*
         Complex.exp (-Complex.I*(0:ℂ)*(x:ℂ))) = if j=k then (1:ℂ) else 0 := by
  simp only [zero_div,sub_zero,add_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one]
  have hcast :
      (∫ x : ℝ, Complex.ofReal (osc j x*osc k x)) =
        Complex.ofReal (∫ x : ℝ, osc j x*osc k x) :=
    integral_complex_ofReal (μ:=(volume : Measure ℝ))
      (f:=fun x : ℝ => osc j x*osc k x)
  calc
    _ = Complex.ofReal (∫ x : ℝ, osc j x*osc k x) := hcast
    _ = _ := by
      rw [normalized_hermite_zero_alias]
      split_ifs <;> simp

#print axioms LLLNormalizedHermiteOrigin.raw_hermite_gram
#print axioms LLLNormalizedHermiteOrigin.normalized_hermite_zero_alias
#print axioms LLLNormalizedHermiteOrigin.physical_zero_angular_mode

end LLLNormalizedHermiteOrigin

/-! Polynomial weighted supremum of the actual normalized Hermite functions.
   The Gaussian alias estimate growing like exp(j²) cannot control the
   omitted fixed-r heat-detector modes. These are literal physical ladder
   identities and a direct weighted Sobolev estimate, without spectral
   Mehler or a hypothetical uniform Hermite seminorm assumption. -/

open Filter Set MeasureTheory Polynomial
open scoped BigOperators
namespace LLLNormalizedHermiteOrigin

private def highAlpha (j : ℕ) : ℝ := Real.sqrt (2*(j:ℝ))/2

private lemma highAlpha_sq (j : ℕ) : highAlpha j^2 = (j:ℝ)/2 := by
  unfold highAlpha
  rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*(j:ℝ))]
  ring

private lemma high_N_succ (j : ℕ) :
    N (j+1) = Real.sqrt (2*((j+1:ℕ):ℝ))*N j := by
  have hs : 0 ≤ 2*((j+1:ℕ):ℝ) := by positivity
  have hpow : N (j+1)^2 = (Real.sqrt (2*((j+1:ℕ):ℝ))*N j)^2 := by
    rw [N_square (j+1),mul_pow,Real.sq_sqrt hs,N_square j,Nat.factorial_succ,Nat.cast_mul,
      pow_succ]
    ring
  exact (sq_eq_sq₀ (N_pos (j+1)).le (mul_nonneg (Real.sqrt_nonneg _) (N_pos j).le)).1 hpow

private lemma high_up_factor (j : ℕ) (x : ℝ) :
    H (j+1) x*Real.exp (-(x^2)/2)/(2*N j) = highAlpha (j+1)*osc (j+1) x := by
  have hpos : 0 < 2*((j+1:ℕ):ℝ) := by positivity
  unfold highAlpha
  change _ = (Real.sqrt (2*((j+1:ℕ):ℝ))/2) *
    (H (j+1) x*Real.exp (-(x^2)/2)/N (j+1))
  rw [high_N_succ]
  field_simp [(N_pos j).ne',(Real.sqrt_pos.mpr hpos).ne'] <;> ring

private lemma high_down_factor (j : ℕ) (x : ℝ) :
    (j:ℝ)*H (j-1) x*Real.exp (-(x^2)/2)/N j = highAlpha j*osc (j-1) x := by
  cases j with
  | zero => simp [highAlpha]
  | succ n =>
    have hpos : 0 < 2*((n+1:ℕ):ℝ) := by positivity
    have hcoef : ((n+1:ℕ):ℝ)/Real.sqrt (2*((n+1:ℕ):ℝ)) = highAlpha (n+1) := by
      apply (div_eq_iff (Real.sqrt_pos.mpr hpos).ne').2
      unfold highAlpha
      calc
        _ = (Real.sqrt (2*((n+1:ℕ):ℝ)))^2/2 := by rw [Real.sq_sqrt hpos.le] <;> ring
        _ = _ := by ring
    change ((n+1:ℕ):ℝ)*H n x*Real.exp (-(x^2)/2)/N (n+1) =
      highAlpha (n+1)*(H n x*Real.exp (-(x^2)/2)/N n)
    rw [high_N_succ]
    calc
      _ = (((n+1:ℕ):ℝ)/Real.sqrt (2*((n+1:ℕ):ℝ))) *
          (H n x*Real.exp (-(x^2)/2)/N n) := by
        field_simp [(Real.sqrt_pos.mpr hpos).ne',(N_pos n).ne'] <;> ring
      _ = _ := by rw [hcoef]

/-- Multiplication by the actual coordinate in the normalized Hermite basis. -/
theorem actual_normalized_oscillator_coordinate_ladder (j : ℕ) (x : ℝ) :
    x*osc j x = highAlpha j*osc (j-1) x + highAlpha (j+1)*osc (j+1) x := by
  rw [← high_down_factor, ← high_up_factor]
  change x*(H j x*Real.exp (-(x^2)/2)/N j) = _
  rw [H_succ j x]
  ring

private lemma high_half_gaussian_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y^2)/2)) (-x*Real.exp (-(x^2)/2)) x := by
  have h : HasDerivAt (fun y : ℝ => -(y^2)) (-(2*x)) x := by
    convert ((hasDerivAt_id x).pow 2).neg using 1 <;> simp <;> ring
  have hd : HasDerivAt (fun y : ℝ => -(y^2)/2) (-(2*x)/2) x := h.div_const 2
  rw [show -(2*x)/2 = -x by ring] at hd
  simpa only [mul_comm] using hd.exp

private def highDOsc (j : ℕ) (x : ℝ) : ℝ :=
  highAlpha j*osc (j-1) x - highAlpha (j+1)*osc (j+1) x

/-- Differential ladder for the very same physically normalized function. -/
theorem actual_normalized_oscillator_derivative_ladder (j : ℕ) (x : ℝ) :
    HasDerivAt (osc j) (highDOsc j x) x := by
  unfold highDOsc
  convert (((H_deriv j x).mul (high_half_gaussian_deriv x)).div_const (N j)) using 1
  rw [← high_down_factor,← high_up_factor,H_succ j x]
  ring

private lemma high_osc_cont (j : ℕ) : Continuous (osc j) :=
  continuous_iff_continuousAt.mpr fun x =>
    (actual_normalized_oscillator_derivative_ladder j x).continuousAt

private def highEnergy (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x ^ 2
private def highX (j : ℕ) (x : ℝ) : ℝ := x*osc j x
private def highXX (j : ℕ) (x : ℝ) : ℝ := x^2*osc j x
private def highW (j : ℕ) (x : ℝ) : ℝ := (1+x^2)*osc j x
private def highWD (j : ℕ) (x : ℝ) : ℝ := (1+x^2)*highDOsc j x
private def highDer (j : ℕ) (x : ℝ) : ℝ := 2*highX j x + highWD j x

private lemma highX_cont (j : ℕ) : Continuous (highX j) :=
  continuous_id.mul (high_osc_cont j)

private lemma highXX_cont (j : ℕ) : Continuous (highXX j) :=
  (continuous_id.pow 2).mul (high_osc_cont j)

private lemma highW_cont (j : ℕ) : Continuous (highW j) :=
  (continuous_const.add (continuous_id.pow 2)).mul (high_osc_cont j)

private lemma highDOsc_cont (j : ℕ) : Continuous (highDOsc j) :=
  (continuous_const.mul (high_osc_cont (j-1))).sub
    (continuous_const.mul (high_osc_cont (j+1)))

private lemma highWD_cont (j : ℕ) : Continuous (highWD j) :=
  (continuous_const.add (continuous_id.pow 2)).mul (highDOsc_cont j)

private lemma highDer_cont (j : ℕ) : Continuous (highDer j) :=
  (continuous_const.mul (highX_cont j)).add (highWD_cont j)

private lemma high_poly_weight_integrable (P : ℝ[X]) (j : ℕ) :
    Integrable (fun x : ℝ => (P.eval x * osc j x)^2) := by
  have he (x : ℝ) : (Real.exp (-(x^2)/2))^2 = g x := by
    unfold g
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hn (x : ℝ) : (P.eval x*osc j x)^2 =
      (N j^2)⁻¹*((P^2*(physPoly j)^2).eval x*g x) := by
    change (P.eval x*(H j x*Real.exp (-(x^2)/2)/N j))^2 = _
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,eval_physPoly]
    rw [mul_pow,div_pow,mul_pow,he]
    ring
  simp_rw [hn]
  exact (polynomial_gaussian_integrable (P^2*(physPoly j)^2)).const_mul _

private lemma high_osc_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (osc j x)^2) := by
  simpa only [Polynomial.eval_one,one_mul] using high_poly_weight_integrable 1 j

private lemma highX_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (highX j x)^2) := by
  simpa only [highX,Polynomial.eval_X] using high_poly_weight_integrable Polynomial.X j

private lemma high_eval_X_mul_X (x : ℝ) :
    ((Polynomial.X : ℝ[X]) * Polynomial.X).eval x = x^2 := by
  simp only [Polynomial.eval_mul,Polynomial.eval_X,pow_two]

private lemma highXX_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (highXX j x)^2) := by
  have h := high_poly_weight_integrable ((Polynomial.X : ℝ[X]) * Polynomial.X) j
  simp_rw [high_eval_X_mul_X] at h
  exact h

private lemma highW_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (highW j x)^2) := by
  have h := high_poly_weight_integrable (1 + (Polynomial.X : ℝ[X]) * Polynomial.X) j
  simp_rw [Polynomial.eval_add,Polynomial.eval_one,high_eval_X_mul_X] at h
  exact h

private lemma highEnergy_osc_one (j : ℕ) : highEnergy (osc j) = 1 := by
  simpa only [highEnergy,pow_two,if_pos rfl] using normalized_hermite_zero_alias j j

private theorem high_two_energy {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfi : Integrable (fun x : ℝ => (f x)^2)) (hgi : Integrable (fun x : ℝ => (g x)^2))
    (a b : ℝ) :
    Integrable (fun x : ℝ => (a*f x+b*g x)^2) ∧
    highEnergy (fun x => a*f x+b*g x) ≤ 2*(a^2*highEnergy f+b^2*highEnergy g) := by
  have hp (x : ℝ) : (a*f x+b*g x)^2 ≤ 2*(a^2*(f x)^2+b^2*(g x)^2) := by
    nlinarith only [sq_nonneg (a*f x-b*g x)]
  have hh : Integrable (fun x : ℝ => 2*(a^2*(f x)^2+b^2*(g x)^2)) :=
    ((hfi.const_mul (a^2)).add (hgi.const_mul (b^2))).const_mul 2
  have hm : Continuous (fun x : ℝ => (a*f x+b*g x)^2) :=
    ((continuous_const.mul hf).add (continuous_const.mul hg)).pow 2
  have hsum : Integrable (fun x : ℝ => (a*f x+b*g x)^2) := by
    refine hh.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (a*f x+b*g x))] using hp x
  refine ⟨hsum, ?_⟩
  unfold highEnergy
  calc
    _ ≤ ∫ x : ℝ, 2*(a^2*(f x)^2+b^2*(g x)^2) := integral_mono hsum hh hp
    _ = _ := by
      rw [integral_const_mul,integral_add (hfi.const_mul (a^2)) (hgi.const_mul (b^2)),
        integral_const_mul,integral_const_mul]

private lemma high_cast_pred_le (j : ℕ) : ((j-1:ℕ):ℝ) ≤ (j:ℝ) := by
  exact_mod_cast (Nat.sub_le j 1)

private lemma highX_energy (j : ℕ) : highEnergy (highX j) ≤ 2*((j:ℝ)+1) := by
  have hrec : highX j =
      fun x => highAlpha j*osc (j-1) x + highAlpha (j+1)*osc (j+1) x :=
    funext (actual_normalized_oscillator_coordinate_ladder j)
  rw [hrec]
  have h := (high_two_energy (high_osc_cont (j-1)) (high_osc_cont (j+1))
    (high_osc_integrable_sq (j-1)) (high_osc_integrable_sq (j+1))
    (highAlpha j) (highAlpha (j+1))).2
  refine h.trans ?_
  simp only [highEnergy_osc_one,highAlpha_sq,Nat.cast_add,Nat.cast_one]
  linarith

private lemma highXX_energy (j : ℕ) : highEnergy (highXX j) ≤ 8*((j:ℝ)+1)^2 := by
  have hrec : highXX j =
      fun x => highAlpha j*highX (j-1) x + highAlpha (j+1)*highX (j+1) x := by
    funext x
    unfold highXX highX
    calc
      _ = x*(x*osc j x) := by ring
      _ = _ := by rw [actual_normalized_oscillator_coordinate_ladder j x]; ring
  rw [hrec]
  have h := (high_two_energy (highX_cont (j-1)) (highX_cont (j+1))
    (highX_integrable_sq (j-1)) (highX_integrable_sq (j+1))
    (highAlpha j) (highAlpha (j+1))).2
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hn₁ : highEnergy (highX (j-1)) ≤ 4*((j:ℝ)+1) :=
    (highX_energy _).trans (by linarith only [high_cast_pred_le j,hj])
  have hn₂ : highEnergy (highX (j+1)) ≤ 4*((j:ℝ)+1) :=
    (highX_energy _).trans (by push_cast; linarith only [hj])
  calc
    _ ≤ _ := h
    _ ≤ 2*(highAlpha j^2*(4*((j:ℝ)+1))+highAlpha (j+1)^2*(4*((j:ℝ)+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hn₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hn₂ (sq_nonneg _))) (by norm_num)
    _ ≤ _ := by
      rw [highAlpha_sq,highAlpha_sq]
      push_cast
      nlinarith only [hj]

private lemma highW_energy (j : ℕ) : highEnergy (highW j) ≤ 18*((j:ℝ)+1)^2 := by
  have hrec : highW j = fun x => (1:ℝ)*osc j x + (1:ℝ)*highXX j x := by
    funext x
    unfold highW highXX
    ring
  rw [hrec]
  have h := (high_two_energy (high_osc_cont j) (highXX_cont j)
    (high_osc_integrable_sq j) (highXX_integrable_sq j) 1 1).2
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hn : (1:ℝ) ≤ ((j:ℝ)+1)^2 := by nlinarith only [hj,sq_nonneg (j:ℝ)]
  calc
    _ ≤ _ := h
    _ ≤ 2*(1+8*((j:ℝ)+1)^2) := by
      simp only [one_pow,one_mul,highEnergy_osc_one]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (highXX_energy j) 1) (by norm_num)
    _ ≤ _ := by nlinarith only [hn]

private lemma highWD_eq (j : ℕ) :
    highWD j = fun x =>
      highAlpha j*highW (j-1) x + (-highAlpha (j+1))*highW (j+1) x := by
  funext x
  unfold highWD highDOsc highW
  ring

private lemma highWD_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (highWD j x)^2) := by
  rw [highWD_eq]
  exact (high_two_energy (highW_cont (j-1)) (highW_cont (j+1))
    (highW_integrable_sq (j-1)) (highW_integrable_sq (j+1))
    (highAlpha j) (-highAlpha (j+1))).1

private lemma highWD_energy (j : ℕ) : highEnergy (highWD j) ≤ 144*((j:ℝ)+1)^3 := by
  rw [highWD_eq]
  have h := (high_two_energy (highW_cont (j-1)) (highW_cont (j+1))
    (highW_integrable_sq (j-1)) (highW_integrable_sq (j+1))
    (highAlpha j) (-highAlpha (j+1))).2
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hp₁ : ((j-1:ℕ):ℝ)+1 ≤ 2*((j:ℝ)+1) :=
    by linarith only [high_cast_pred_le j,hj]
  have hp₂ : ((j+1:ℕ):ℝ)+1 ≤ 2*((j:ℝ)+1) := by push_cast; linarith only [hj]
  have hs (i : ℕ) (hi : (i:ℝ)+1 ≤ 2*((j:ℝ)+1)) :
      highEnergy (highW i) ≤ 72*((j:ℝ)+1)^2 := by
    have hz := pow_le_pow_left₀ (show 0 ≤ (i:ℝ)+1 by positivity) hi (2:ℕ)
    exact (highW_energy i).trans (by nlinarith only [hz])
  have h₁ := hs (j-1) hp₁
  have h₂ := hs (j+1) hp₂
  calc
    _ ≤ _ := h
    _ ≤ 2*(highAlpha j^2*(72*((j:ℝ)+1)^2)+(-highAlpha (j+1))^2*(72*((j:ℝ)+1)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))) (by norm_num)
    _ ≤ _ := by
      rw [neg_sq,highAlpha_sq,highAlpha_sq]
      push_cast
      nlinarith only [sq_nonneg ((j:ℝ)+1)]

private lemma highDer_hasDeriv (j : ℕ) (x : ℝ) :
    HasDerivAt (highW j) (highDer j x) x := by
  have hpoly : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    convert (hasDerivAt_const_add_iff (1:ℝ)).2 ((hasDerivAt_id x).pow 2) using 1 <;>
      simp only [id_eq] <;> ring
  convert hpoly.mul (actual_normalized_oscillator_derivative_ladder j x) using 1
  unfold highDer highX highWD
  ring

private lemma highDer_integrable_sq (j : ℕ) : Integrable (fun x : ℝ => (highDer j x)^2) := by
  have hs := (high_two_energy (highX_cont j) (highWD_cont j)
    (highX_integrable_sq j) (highWD_integrable_sq j) 2 1).1
  simpa only [highDer,one_mul] using hs

private lemma highDer_energy (j : ℕ) : highEnergy (highDer j) ≤ 304*((j:ℝ)+1)^3 := by
  have hs := (high_two_energy (highX_cont j) (highWD_cont j)
    (highX_integrable_sq j) (highWD_integrable_sq j) 2 1).2
  have hs' : highEnergy (highDer j) ≤ 2*(4*highEnergy (highX j) + highEnergy (highWD j)) := by
    simpa only [highDer,one_mul,one_pow,show (2:ℝ)^2=4 by norm_num] using hs
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hc : (j:ℝ)+1 ≤ ((j:ℝ)+1)^3 := by
    have h1 : (1:ℝ) ≤ (j:ℝ)+1 := by linarith only [hj]
    have h2 := pow_le_pow_right₀ h1 (show (1:ℕ)≤3 by omega)
    simpa only [pow_one] using h2
  calc
    _ ≤ _ := hs'
    _ ≤ 2*(4*(2*((j:ℝ)+1)) + 144*((j:ℝ)+1)^3) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (highX_energy j) (by norm_num)) (highWD_energy j)) (by norm_num)
    _ ≤ _ := by nlinarith only [hc]

private lemma high_pointwise_from_sq_integral {f f' : ℝ → ℝ}
    (h' : ∀ x : ℝ, HasDerivAt f (f' x) x) (hc' : Continuous f')
    (h1 : Integrable (fun x : ℝ => (f x)^2)) (h2 : Integrable (fun x : ℝ => (f' x)^2))
    (x : ℝ) : (f x)^2 ≤ highEnergy f + highEnergy f' := by
  let D : ℝ → ℝ := fun y => 2*f y*f' y
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (h' y).continuousAt
  have hi : Integrable (fun y : ℝ => (f y)^2+(f' y)^2) := h1.add h2
  have hb (y : ℝ) : ‖D y‖ ≤ (f y)^2+(f' y)^2 := by
    simp only [D,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    nlinarith only [sq_nonneg (|f y|-|f' y|),sq_abs (f y),sq_abs (f' y)]
  have hd : Integrable D := hi.mono'
    ((continuous_const.mul hc).mul hc').aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hD (y : ℝ) : HasDerivAt (fun z : ℝ => (f z)^2) (D y) y := by
    convert (h' y).pow 2 using 1 <;> unfold D <;> ring
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=x)
    (fun y _ => hD y) hd.integrableOn h1.integrableOn
  have hf := integral_Iic_of_hasDerivAt_of_tendsto' (a:=x)
    (fun y _ => hD y) hd.integrableOn hlim
  rw [sub_zero] at hf
  have hI : ∀ y : ℝ, 0 ≤ (f y)^2+(f' y)^2 := fun y => add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ∫ y in Set.Iic x, D y := hf.symm
    _ ≤ ∫ y in Set.Iic x, (f y)^2+(f' y)^2 :=
      integral_mono hd.integrableOn hi.integrableOn
        (fun y => (le_abs_self (D y)).trans (by simpa only [Real.norm_eq_abs] using hb y))
    _ ≤ ∫ y : ℝ, (f y)^2+(f' y)^2 := setIntegral_le_integral hi (ae_of_all _ hI)
    _ = _ := by rw [integral_add h1 h2] <;> rfl

/-- Polynomial weighted pointwise bound for the actual physical normalized
Hermite oscillator, uniform in all orders and all real coordinates.
Unlike exp(O(j²)) bounds this is suitable for a fixed-r high-mode sum. -/
theorem actual_oscillator_weighted_polynomial_envelope (j : ℕ) (x : ℝ) :
    |osc j x| ≤ 18*((j:ℝ)+1)^2/(1+x^2) := by
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have h1 : (1:ℝ) ≤ (j:ℝ)+1 := by linarith only [hj]
  have h0 : 0 ≤ (j:ℝ)+1 := zero_le_one.trans h1
  have ha : ((j:ℝ)+1)^2 ≤ ((j:ℝ)+1)^4 := pow_le_pow_right₀ h1 (show (2:ℕ)≤4 by omega)
  have hb : ((j:ℝ)+1)^3 ≤ ((j:ℝ)+1)^4 := pow_le_pow_right₀ h1 (show (3:ℕ)≤4 by omega)
  have hs : (highW j x)^2 ≤ (18*((j:ℝ)+1)^2)^2 := by
    calc
      _ ≤ highEnergy (highW j) + highEnergy (highDer j) :=
        high_pointwise_from_sq_integral (highDer_hasDeriv j) (highDer_cont j)
          (highW_integrable_sq j) (highDer_integrable_sq j) x
      _ ≤ 18*((j:ℝ)+1)^2+304*((j:ℝ)+1)^3 := add_le_add (highW_energy j) (highDer_energy j)
      _ ≤ _ := by nlinarith only [ha,hb,pow_nonneg h0 4]
  have hp : 0 < (1:ℝ)+x^2 := by positivity
  apply (le_div_iff₀ hp).2
  have ha' : |highW j x| ≤ 18*((j:ℝ)+1)^2 :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs])
  rw [highW,abs_mul,abs_of_pos hp,mul_comm (1+x^2)] at ha'
  exact ha'

#print axioms LLLNormalizedHermiteOrigin.actual_normalized_oscillator_coordinate_ladder
#print axioms LLLNormalizedHermiteOrigin.actual_normalized_oscillator_derivative_ladder
#print axioms LLLNormalizedHermiteOrigin.actual_oscillator_weighted_polynomial_envelope

end LLLNormalizedHermiteOrigin

/-! The literal normalized spectral Mehler series, without assuming
    completeness of the Hermite system or a spectral expansion. -/

open Filter Set
open scoped BigOperators Topology
namespace LLLNormalizedHermiteOrigin

/-- The product of the two actual normalized oscillator eigenfunctions. -/
def physicalMehlerCoefficient (x y : ℝ) (j : ℕ) : ℝ := osc j x * osc j y

private def mehlerRawProduct (x y : ℝ) (j : ℕ) : ℝ := H j x * H j y
private def mehlerDenom (j : ℕ) : ℝ := (2:ℝ)^j*(j.factorial:ℝ)
private def mehlerBase (x y : ℝ) : ℝ :=
  Real.exp (-(x^2+y^2)/2) / Real.sqrt Real.pi

private lemma mehlerDenom_pos (j : ℕ) : 0 < mehlerDenom j := by
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold mehlerDenom
  positivity

private lemma mehlerDenom_succ (j : ℕ) :
    mehlerDenom (j+1) = (2*((j:ℝ)+1))*mehlerDenom j := by
  unfold mehlerDenom
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

private lemma mehler_den_mul_coefficient (x y : ℝ) (j : ℕ) :
    mehlerDenom j*physicalMehlerCoefficient x y j =
      mehlerBase x y*mehlerRawProduct x y j := by
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have hN := N_pos j
  have hN2 : N j^2 = Real.sqrt Real.pi*mehlerDenom j := N_square j
  have he : Real.exp (-(x^2)/2)*Real.exp (-(y^2)/2) =
      Real.exp (-(x^2+y^2)/2) := by rw [← Real.exp_add]; congr 1 <;> ring
  apply mul_left_cancel₀ hπ.ne'
  calc
    _ = (N j)^2 * physicalMehlerCoefficient x y j := by rw [hN2,mul_assoc]
    _ = (H j x*H j y)*(Real.exp (-(x^2)/2)*Real.exp (-(y^2)/2)) := by
      change (N j)^2*((H j x*Real.exp (-(x^2)/2)/N j)*
        (H j y*Real.exp (-(y^2)/2)/N j)) = _
      field_simp [hN.ne'] <;> ring
    _ = _ := by rw [he]; unfold mehlerBase mehlerRawProduct; field_simp [hπ.ne'] <;> ring

private lemma mehler_coefficient_eq (x y : ℝ) (j : ℕ) :
    physicalMehlerCoefficient x y j = (mehlerBase x y*mehlerRawProduct x y j)/mehlerDenom j :=
  (eq_div_iff (mehlerDenom_pos j).ne').mpr
    (by simpa only [mul_comm (physicalMehlerCoefficient x y j)] using mehler_den_mul_coefficient x y j)

private lemma mehler_raw_diagonal_recurrence (x y : ℝ) (k : ℕ) :
    mehlerRawProduct x y (k+4) =
      (4*x*y)*mehlerRawProduct x y (k+3) +
      (4*((k:ℝ)+3)*(2*((k:ℝ)+3)-1-2*(x^2+y^2)))*mehlerRawProduct x y (k+2) +
      (16*((k:ℝ)+3)*((k:ℝ)+2)*x*y)*mehlerRawProduct x y (k+1) -
      (16*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1)^2)*mehlerRawProduct x y k := by
  have step (m : ℕ) (t : ℝ) :
      H (m+2) t = 2*t*H (m+1) t - 2*((m:ℝ)+1)*H m t := by
    simp only [LLLLiteralHermiteMehler.herm]
  simp only [mehlerRawProduct,step (k+2) x,step (k+2) y,step (k+1) x,
    step (k+1) y,step k x,step k y,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private lemma mehler_denom_one_back (x y : ℝ) (k : ℕ) :
    mehlerDenom (k+1)*physicalMehlerCoefficient x y k =
      (2*((k:ℝ)+1))*(mehlerBase x y*mehlerRawProduct x y k) := by
  rw [mehlerDenom_succ,mul_assoc,mehler_den_mul_coefficient]

private lemma mehler_denom_two_back (x y : ℝ) (k : ℕ) :
    mehlerDenom (k+2)*physicalMehlerCoefficient x y k =
      (4*((k:ℝ)+2)*((k:ℝ)+1))*(mehlerBase x y*mehlerRawProduct x y k) := by
  rw [show k+2=(k+1)+1 by omega,mehlerDenom_succ,mul_assoc,mehler_denom_one_back]
  push_cast
  ring

private lemma mehler_denom_three_back (x y : ℝ) (k : ℕ) :
    mehlerDenom (k+3)*physicalMehlerCoefficient x y k =
      (8*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1))*(mehlerBase x y*mehlerRawProduct x y k) := by
  rw [show k+3=(k+2)+1 by omega,mehlerDenom_succ,mul_assoc,mehler_denom_two_back]
  push_cast
  ring

private lemma mehler_denom_derivative_coefficient (x y : ℝ) (k : ℕ) :
    mehlerDenom k*(((k:ℝ)+1)*physicalMehlerCoefficient x y (k+1)) =
      (1/2:ℝ)*(mehlerBase x y*mehlerRawProduct x y (k+1)) := by
  calc
    _ = (1/2:ℝ)*(mehlerDenom (k+1)*physicalMehlerCoefficient x y (k+1)) := by
      rw [mehlerDenom_succ]; ring
    _ = _ := by rw [mehler_den_mul_coefficient]

private lemma mehler_normalized_diagonal_recurrence_from_three (x y : ℝ) (k : ℕ) :
    (((k:ℝ)+4)*physicalMehlerCoefficient x y (k+4)) =
      (2*x*y)*physicalMehlerCoefficient x y (k+3) +
      (2*((k:ℝ)+3)-1-2*(x^2+y^2))*physicalMehlerCoefficient x y (k+2) +
      (2*x*y)*physicalMehlerCoefficient x y (k+1) -
      ((k:ℝ)+1)*physicalMehlerCoefficient x y k := by
  let d := mehlerDenom (k+3)
  let e := mehlerBase x y
  let P := mehlerRawProduct x y
  let c := physicalMehlerCoefficient x y
  have hnext : d*(((k:ℝ)+4)*c (k+4)) = (1/2:ℝ)*(e*P (k+4)) := by
    rw [show (k:ℝ)+4=(((k+3:ℕ):ℝ)+1) by push_cast <;> ring]
    exact mehler_denom_derivative_coefficient x y (k+3)
  have h0 : d*c (k+3) = e*P (k+3) := mehler_den_mul_coefficient x y (k+3)
  have h1 : d*c (k+2) = 2*((k:ℝ)+3)*(e*P (k+2)) := by
    calc
      _ = (2*(((k+2:ℕ):ℝ)+1))*(e*P (k+2)) := mehler_denom_one_back x y (k+2)
      _ = _ := by push_cast <;> ring
  have h2 : d*c (k+1) = (4*((k:ℝ)+3)*((k:ℝ)+2))*(e*P (k+1)) := by
    calc
      _ = (4*(((k+1:ℕ):ℝ)+2)*(((k+1:ℕ):ℝ)+1))*(e*P (k+1)) :=
        mehler_denom_two_back x y (k+1)
      _ = _ := by push_cast <;> ring
  have h3 : d*c k = (8*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1))*(e*P k) :=
    mehler_denom_three_back x y k
  have hP : P (k+4) =
      (4*x*y)*P (k+3) +
      (4*((k:ℝ)+3)*(2*((k:ℝ)+3)-1-2*(x^2+y^2)))*P (k+2) +
      (16*((k:ℝ)+3)*((k:ℝ)+2)*x*y)*P (k+1) -
      (16*((k:ℝ)+3)*((k:ℝ)+2)*((k:ℝ)+1)^2)*P k :=
    mehler_raw_diagonal_recurrence x y k
  apply mul_left_cancel₀ (show d ≠ 0 from (mehlerDenom_pos _).ne')
  change d*(((k:ℝ)+4)*c (k+4)) =
    d*((2*x*y)*c (k+3) + (2*((k:ℝ)+3)-1-2*(x^2+y^2))*c (k+2) +
      (2*x*y)*c (k+1) - ((k:ℝ)+1)*c k)
  have hh :
      d*((2*x*y)*c (k+3) + (2*((k:ℝ)+3)-1-2*(x^2+y^2))*c (k+2) +
        (2*x*y)*c (k+1)-((k:ℝ)+1)*c k) =
       (2*x*y)*(d*c (k+3)) + (2*((k:ℝ)+3)-1-2*(x^2+y^2))*(d*c (k+2)) +
         (2*x*y)*(d*c (k+1))-((k:ℝ)+1)*(d*c k) := by ring
  rw [hnext,hh,h0,h1,h2,h3,hP]
  ring

private def mehlerShift (c : ℕ → ℝ) (k j : ℕ) : ℝ :=
  if j<k then 0 else c (j-k)
private def mehlerDerivativeCoefficient (x y : ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1)*physicalMehlerCoefficient x y (j+1)

private lemma mehler_shift_derivative_four_from_three (x y : ℝ) (k : ℕ) :
    mehlerShift (mehlerDerivativeCoefficient x y) 4 (k+3) =
      (k:ℝ)*physicalMehlerCoefficient x y k := by
  cases k with
  | zero => simp [mehlerShift]
  | succ k =>
      rw [mehlerShift,if_neg (by omega),show k+1+3-4=k by omega]
      simp only [mehlerDerivativeCoefficient,Nat.cast_succ]

/-- Exact coefficient recurrence obtained by multiplying the two physical
Hermite recursions, in the form used by the Mehler scalar differential equation. -/
theorem actual_normalized_mehler_coefficient_recurrence (x y : ℝ) (j : ℕ) :
    mehlerDerivativeCoefficient x y j =
      (2*x*y)*physicalMehlerCoefficient x y j +
      (1-2*(x^2+y^2))*mehlerShift (physicalMehlerCoefficient x y) 1 j +
      (2*x*y)*mehlerShift (physicalMehlerCoefficient x y) 2 j -
      mehlerShift (physicalMehlerCoefficient x y) 3 j +
      2*mehlerShift (mehlerDerivativeCoefficient x y) 2 j -
      mehlerShift (mehlerDerivativeCoefficient x y) 4 j := by
  by_cases hj : j<3
  · have hh : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hh with rfl | rfl | rfl <;>
      norm_num [mehlerDerivativeCoefficient,mehlerShift,mehler_coefficient_eq,
        mehlerDenom,mehlerRawProduct,LLLLiteralHermiteMehler.herm,Nat.factorial] <;> ring
  · have h3 : 3≤j := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
    rw [show j=k+3 by omega]
    rw [mehler_shift_derivative_four_from_three]
    have h₁ : ¬ k+3<1 := by omega
    have h₂ : ¬ k+3<2 := by omega
    have h₃ : ¬ k+3<3 := by omega
    simp only [mehlerShift,if_neg h₁,if_neg h₂,if_neg h₃,
      show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,show k+3-3=k by omega,
      mehlerDerivativeCoefficient,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have h := mehler_normalized_diagonal_recurrence_from_three x y k
    nlinarith only [h]

private def mehlerRho : ℝ := 3/4
private def mehlerInterval : Set ℝ := Ioo (-mehlerRho) mehlerRho

/-- Spectral Mehler series in the exact physical oscillator normalization. -/
def literalPhysicalMehlerSeries (x y t : ℝ) : ℝ :=
  ∑' n : ℕ, physicalMehlerCoefficient x y n*t^n

private def mehlerDerivativeTerm (x y t : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*physicalMehlerCoefficient x y n*t^(n-1)

private lemma mehler_rho_pos : 0 < mehlerRho := by norm_num [mehlerRho]
private lemma mehler_rho_lt_one : mehlerRho < 1 := by norm_num [mehlerRho]

private lemma mehler_abs_of_mem {t : ℝ} (ht : t ∈ mehlerInterval) : |t| ≤ mehlerRho := by
  exact abs_le.mpr ⟨ht.1.le,ht.2.le⟩

private lemma mehler_weighted_geometric_summable (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k*mehlerRho^n) := by
  have hR : ‖mehlerRho‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos mehler_rho_pos]; exact mehler_rho_lt_one
  have h := summable_pow_mul_geometric_of_norm_lt_one k hR
  have h' := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^k*mehlerRho^n) 1).2 h
  have he : (fun n : ℕ => ((n:ℝ)+1)^k*mehlerRho^n) =
      (fun n : ℕ => (4/3:ℝ)*((↑(n+1):ℝ)^k*mehlerRho^(n+1))) := by
    funext n
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    unfold mehlerRho
    ring
  rw [he]
  exact h'.mul_left (4/3:ℝ)

private lemma mehler_bare_oscillator_bound (x : ℝ) (j : ℕ) :
    |osc j x| ≤ 18*((j:ℝ)+1)^2 :=
  (actual_oscillator_weighted_polynomial_envelope j x).trans
    (div_le_self (by positivity) (by nlinarith only [sq_nonneg x]))

private lemma mehler_coefficient_bound (x y : ℝ) (j : ℕ) :
    |physicalMehlerCoefficient x y j| ≤ 324*((j:ℝ)+1)^4 := by
  rw [physicalMehlerCoefficient,abs_mul]
  calc
    _ ≤ (18*((j:ℝ)+1)^2)*(18*((j:ℝ)+1)^2) :=
      mul_le_mul (mehler_bare_oscillator_bound x j) (mehler_bare_oscillator_bound y j)
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma mehler_series_abs_summable (x y t : ℝ) (ht : |t| ≤ mehlerRho) :
    Summable (fun n : ℕ => ‖physicalMehlerCoefficient x y n*t^n‖) := by
  have hg := (mehler_weighted_geometric_summable 4).mul_left (324:ℝ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _ ≤ (324*((n:ℝ)+1)^4)*mehlerRho^n :=
      mul_le_mul (mehler_coefficient_bound x y n) (pow_le_pow_left₀ (abs_nonneg t) ht n)
        (pow_nonneg (abs_nonneg t) _) (by positivity)
    _ = _ := by ring

private lemma mehler_derivative_term_bound (x y t : ℝ) (ht : |t| ≤ mehlerRho) (n : ℕ) :
    ‖mehlerDerivativeTerm x y t n‖ ≤ 432*((n:ℝ)+1)^5*mehlerRho^n := by
  have hpow : |t|^(n-1) ≤ (4/3:ℝ)*mehlerRho^n := by
    cases n with
    | zero => norm_num
    | succ n =>
        rw [Nat.succ_sub_one]
        calc
          _ ≤ mehlerRho^n := pow_le_pow_left₀ (abs_nonneg t) ht n
          _ = _ := by rw [pow_succ]; unfold mehlerRho; ring
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hG : 0 ≤ mehlerRho := mehler_rho_pos.le
  rw [Real.norm_eq_abs,mehlerDerivativeTerm,abs_mul,abs_mul,abs_of_nonneg hn,abs_pow]
  calc
    _ ≤ (((n:ℝ)+1)*(324*((n:ℝ)+1)^4))*((4/3:ℝ)*mehlerRho^n) :=
      mul_le_mul (mul_le_mul (by linarith) (mehler_coefficient_bound x y n)
        (abs_nonneg _) (by positivity)) hpow (pow_nonneg (abs_nonneg t) _) (by positivity)
    _ = _ := by ring

private lemma mehler_derivative_term_norm_summable (x y t : ℝ) (ht : |t| ≤ mehlerRho) :
    Summable (fun n : ℕ => ‖mehlerDerivativeTerm x y t n‖) := by
  have hg := (mehler_weighted_geometric_summable 5).mul_left (432:ℝ)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by simpa only [mul_assoc] using mehler_derivative_term_bound x y t ht n) hg

private lemma mehler_derivative_series_summable (x y t : ℝ) (ht : |t| ≤ mehlerRho) :
    Summable (fun n : ℕ => mehlerDerivativeCoefficient x y n*t^n) := by
  have hs := (mehler_derivative_term_norm_summable x y t ht).of_norm
  have hh := (summable_nat_add_iff (f := mehlerDerivativeTerm x y t) 1).2 hs
  simpa only [mehlerDerivativeTerm,mehlerDerivativeCoefficient,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel] using hh

private lemma mehler_derivative_series_shift (x y t : ℝ) (ht : |t| ≤ mehlerRho) :
    (∑' n : ℕ, mehlerDerivativeTerm x y t n) =
      ∑' n : ℕ, mehlerDerivativeCoefficient x y n*t^n := by
  have hs := (mehler_derivative_term_norm_summable x y t ht).of_norm
  rw [hs.tsum_eq_zero_add]
  simp only [mehlerDerivativeTerm,mehlerDerivativeCoefficient,Nat.cast_zero,zero_mul,zero_add,
    Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]

/-- Differentiation of the actual normalized Hermite series, not an assumed
differential equation for a replacement kernel. -/
theorem actual_literal_mehler_series_hasDerivAt (x y t : ℝ) (ht : t ∈ mehlerInterval) :
    HasDerivAt (literalPhysicalMehlerSeries x y)
      (∑' n : ℕ, mehlerDerivativeCoefficient x y n*t^n) t := by
  let f : ℕ → ℝ → ℝ := fun N z => ∑ n ∈ Finset.range N, physicalMehlerCoefficient x y n*z^n
  let df : ℕ → ℝ → ℝ := fun N z => ∑ n ∈ Finset.range N, mehlerDerivativeTerm x y z n
  have hg := (mehler_weighted_geometric_summable 5).mul_left (432:ℝ)
  have hu : TendstoUniformlyOn df (fun z => ∑' n : ℕ, mehlerDerivativeTerm x y z n) atTop
      mehlerInterval :=
    tendstoUniformlyOn_tsum_nat hg (fun n z hz =>
      by simpa only [mul_assoc] using mehler_derivative_term_bound x y z (mehler_abs_of_mem hz) n)
  have hf : ∀ᶠ N : ℕ in atTop, ∀ z ∈ mehlerInterval, HasDerivAt (f N) (df N z) z :=
    Filter.Eventually.of_forall (fun N z _ => by
      apply HasDerivAt.fun_sum
      intro n _
      change HasDerivAt (fun u : ℝ => physicalMehlerCoefficient x y n*u^n)
        (mehlerDerivativeTerm x y z n) z
      convert (hasDerivAt_pow n z).const_mul (physicalMehlerCoefficient x y n) using 1
      unfold mehlerDerivativeTerm
      ring)
  have hlim (z : ℝ) (hz : z ∈ mehlerInterval) :
      Tendsto (fun N => f N z) atTop (𝓝 (literalPhysicalMehlerSeries x y z)) :=
    (mehler_series_abs_summable x y z (mehler_abs_of_mem hz)).of_norm.hasSum.tendsto_sum_nat
  have h := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu hf hlim ht
  rw [mehler_derivative_series_shift x y t (mehler_abs_of_mem ht)] at h
  exact h

private lemma mehler_tsum_shift {c : ℕ → ℝ} {t : ℝ} (k : ℕ)
    (hs : Summable (fun n : ℕ => c n*t^n)) :
    Summable (fun n : ℕ => mehlerShift c k n*t^n) ∧
      (∑' n : ℕ, mehlerShift c k n*t^n) = t^k*(∑' n : ℕ, c n*t^n) := by
  let f : ℕ → ℝ := fun n => mehlerShift c k n*t^n
  have he : (fun n : ℕ => f (n+k)) = fun n : ℕ => t^k*(c n*t^n) := by
    funext n
    simp only [f,mehlerShift,if_neg (show ¬ n+k<k by omega),
      show n+k-k=n by omega,pow_add]
    ring
  have htail : Summable (fun n : ℕ => f (n+k)) := by rw [he]; exact hs.mul_left (t^k)
  have h : Summable f := (summable_nat_add_iff k).1 htail
  refine ⟨h,?_⟩
  have hz : ∑ n ∈ Finset.range k, f n = 0 := Finset.sum_eq_zero (fun n hn => by
    simp only [f,mehlerShift,if_pos (Finset.mem_range.1 hn),zero_mul])
  have hjoin := Summable.sum_add_tsum_nat_add k h
  rw [hz,zero_add] at hjoin
  change (∑' n : ℕ, f n) = _
  rw [← hjoin,he,tsum_mul_left]

private lemma mehler_hasSum_shift {c : ℕ → ℝ} {t v : ℝ} (k : ℕ)
    (h : HasSum (fun n : ℕ => c n*t^n) v) :
    HasSum (fun n : ℕ => mehlerShift c k n*t^n) (t^k*v) := by
  have hh := mehler_tsum_shift k h.summable
  have he := hh.1.hasSum
  rw [hh.2,h.tsum_eq] at he
  exact he

private def mehlerODEFactor (t : ℝ) : ℝ := (1-t^2)^2
private def mehlerODEPolynomial (x y t : ℝ) : ℝ :=
  2*x*y + (1-2*(x^2+y^2))*t + 2*x*y*t^2-t^3

/-- The differential equation derived from the physical oscillator series. -/
theorem actual_literal_mehler_series_ode (x y t : ℝ) (ht : t ∈ mehlerInterval) :
    mehlerODEFactor t*(∑' n : ℕ, mehlerDerivativeCoefficient x y n*t^n) =
      mehlerODEPolynomial x y t * literalPhysicalMehlerSeries x y t := by
  let c := physicalMehlerCoefficient x y
  let d := mehlerDerivativeCoefficient x y
  let U := literalPhysicalMehlerSeries x y t
  let V := ∑' n : ℕ, mehlerDerivativeCoefficient x y n*t^n
  let a : ℝ := 2*x*y
  let b : ℝ := 1-2*(x^2+y^2)
  have hc : HasSum (fun n : ℕ => c n*t^n) U :=
    (mehler_series_abs_summable x y t (mehler_abs_of_mem ht)).of_norm.hasSum
  have hd : HasSum (fun n : ℕ => d n*t^n) V :=
    (mehler_derivative_series_summable x y t (mehler_abs_of_mem ht)).hasSum
  have h1 := (mehler_hasSum_shift 1 hc).mul_left b
  have h2 := (mehler_hasSum_shift 2 hc).mul_left a
  have h3 := mehler_hasSum_shift 3 hc
  have h4 := (mehler_hasSum_shift 2 hd).mul_left (2:ℝ)
  have h5 := mehler_hasSum_shift 4 hd
  have htotal := (((((hc.mul_left a).add h1).add h2).sub h3).add h4).sub h5
  let f : ℕ → ℝ := fun n =>
      a*(c n*t^n)+b*(mehlerShift c 1 n*t^n)+a*(mehlerShift c 2 n*t^n)-
      mehlerShift c 3 n*t^n+2*(mehlerShift d 2 n*t^n)-mehlerShift d 4 n*t^n
  have hf : HasSum f (a*U+b*(t^1*U)+a*(t^2*U)-t^3*U+2*(t^2*V)-t^4*V) := htotal
  have heq : (fun n : ℕ => d n*t^n) = f := by
    funext n
    have hrec : d n = a*c n+b*mehlerShift c 1 n+a*mehlerShift c 2 n-
        mehlerShift c 3 n+2*mehlerShift d 2 n-mehlerShift d 4 n :=
      actual_normalized_mehler_coefficient_recurrence x y n
    change d n*t^n = a*(c n*t^n)+b*(mehlerShift c 1 n*t^n)+
      a*(mehlerShift c 2 n*t^n)-mehlerShift c 3 n*t^n+
      2*(mehlerShift d 2 n*t^n)-mehlerShift d 4 n*t^n
    rw [hrec]
    ring
  rw [heq] at hd
  have hEq := hd.unique hf
  change (1-t^2)^2*V = (a+b*t+a*t^2-t^3)*U
  linear_combination hEq

private def mehlerClosedDenom (t : ℝ) : ℝ := 1-t^2
private def mehlerClosedNumer (x y t : ℝ) : ℝ :=
  (-(1+t^2)*(x^2+y^2)+4*t*x*y)/2

/-- The literal closed Gaussian Mehler kernel. -/
def literalPhysicalMehlerGaussian (x y t : ℝ) : ℝ :=
  Real.exp (mehlerClosedNumer x y t/mehlerClosedDenom t) /
    (Real.sqrt Real.pi*Real.sqrt (mehlerClosedDenom t))

private lemma mehler_denom_pos_of_mem {t : ℝ} (ht : t ∈ mehlerInterval) :
    0 < mehlerClosedDenom t := by
  have h : |t| ≤ (3/4:ℝ) := mehler_abs_of_mem ht
  have hh : t^2 ≤ (3/4:ℝ)^2 := by simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg t) (by norm_num)).2 h
  unfold mehlerClosedDenom
  nlinarith only [hh]

private lemma mehler_gaussian_pos (x y : ℝ) {t : ℝ} (ht : t ∈ mehlerInterval) :
    0 < literalPhysicalMehlerGaussian x y t := by
  unfold literalPhysicalMehlerGaussian
  exact div_pos (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
    (Real.sqrt_pos.mpr (mehler_denom_pos_of_mem ht)))

private lemma mehler_denominator_deriv (t : ℝ) :
    HasDerivAt mehlerClosedDenom (-2*t) t := by
  convert (hasDerivAt_const t (c:=(1:ℝ))).sub (hasDerivAt_pow 2 t) using 1 <;>
    norm_num <;> ring

private lemma mehler_numerator_deriv (x y t : ℝ) :
    HasDerivAt (mehlerClosedNumer x y)
      ((-(2*t)*(x^2+y^2)+4*x*y)/2) t := by
  have hpow := (hasDerivAt_pow 2 t)
  have hsum := (hasDerivAt_const t (c:=(1:ℝ))).add hpow
  have hquad := hsum.neg.mul_const (x^2+y^2)
  have hlin := (((hasDerivAt_id t).const_mul (4:ℝ)).mul_const x).mul_const y
  convert (hquad.add hlin).div_const (2:ℝ) using 1
  simp only [id_eq,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,zero_add,mul_one]

private lemma mehler_gaussian_deriv (x y t : ℝ) (ht : t ∈ mehlerInterval) :
    HasDerivAt (literalPhysicalMehlerGaussian x y)
      ((mehlerODEPolynomial x y t/mehlerODEFactor t)*literalPhysicalMehlerGaussian x y t) t := by
  let d := mehlerClosedDenom t
  let e := mehlerClosedNumer x y t
  let s := Real.sqrt d
  let c := Real.sqrt Real.pi
  let b : ℝ := (-(2*t)*(x^2+y^2)+4*x*y)/2
  let W := Real.exp (e/d)
  have hd : 0 < d := mehler_denom_pos_of_mem ht
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hc : 0 < c := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : s*s = d := Real.mul_self_sqrt hd.le
  have he := mehler_numerator_deriv x y t
  have hD := mehler_denominator_deriv t
  have hExp : HasDerivAt (fun z => Real.exp (mehlerClosedNumer x y z/mehlerClosedDenom z))
      (W*((b*d-e*(-2*t))/d^2)) t := by
    exact (he.div hD hd.ne').exp
  have hSqrt : HasDerivAt (fun z => c*Real.sqrt (mehlerClosedDenom z))
      (c*((-2*t)/(2*s))) t := by
    exact (hD.sqrt hd.ne').const_mul c
  have hder := hExp.div hSqrt (mul_ne_zero hc.ne' hs.ne')
  have hid : (W*((b*d-e*(-2*t))/d^2)*(c*s)-W*(c*((-2*t)/(2*s))))/(c*s)^2 =
      ((mehlerODEPolynomial x y t/mehlerODEFactor t)*(W/(c*s))) := by
    have hDpoly : mehlerODEPolynomial x y t = b*d-e*(-2*t)+t*d := by
      unfold mehlerODEPolynomial
      dsimp [b,d,e,mehlerClosedDenom,mehlerClosedNumer]
      ring
    have hFac : mehlerODEFactor t = d^2 := rfl
    calc
      _ = W/(c*s) * (((b*d-e*(-2*t))/d^2) + t/(s*s)) := by
        field_simp [hd.ne',hc.ne',hs.ne'] <;> ring
      _ = W/(c*s) * ((b*d-e*(-2*t)+t*d)/d^2) := by rw [hsq]; field_simp [hd.ne',hc.ne',hs.ne'] <;> ring
      _ = _ := by rw [hDpoly,hFac]; ring
  have hder' : HasDerivAt (literalPhysicalMehlerGaussian x y)
      ((W*((b*d-e*(-2*t))/d^2)*(c*s)-W*(c*((-2*t)/(2*s))))/(c*s)^2) t := hder
  rw [hid] at hder'
  exact hder'

private lemma mehler_series_zero (x y : ℝ) :
    literalPhysicalMehlerSeries x y 0 = mehlerBase x y := by
  unfold literalPhysicalMehlerSeries
  rw [tsum_eq_single 0]
  · simp [mehler_coefficient_eq,mehlerDenom,mehlerRawProduct,LLLLiteralHermiteMehler.herm]
  · intro n hn
    simp [zero_pow hn]

private lemma mehler_gaussian_zero (x y : ℝ) :
    literalPhysicalMehlerGaussian x y 0 = mehlerBase x y := by
  simp [literalPhysicalMehlerGaussian,mehlerClosedNumer,mehlerClosedDenom,mehlerBase]

private lemma mehler_quotient_deriv_zero (x y t : ℝ) (ht : t ∈ mehlerInterval) :
    HasDerivAt (fun r => literalPhysicalMehlerSeries x y r/literalPhysicalMehlerGaussian x y r)
      0 t := by
  let d := mehlerODEFactor t
  let p := mehlerODEPolynomial x y t
  let F := literalPhysicalMehlerSeries x y t
  let G := literalPhysicalMehlerGaussian x y t
  let V := ∑' n : ℕ, mehlerDerivativeCoefficient x y n*t^n
  have hd : d ≠ 0 :=
    pow_ne_zero 2 (mehler_denom_pos_of_mem ht).ne'
  have hode : d*V = p*F := actual_literal_mehler_series_ode x y t ht
  have hV : V = (p/d)*F := by
    apply mul_left_cancel₀ hd
    calc
      _ = p*F := hode
      _ = _ := by field_simp [hd] <;> ring
  have hF : HasDerivAt (literalPhysicalMehlerSeries x y) V t :=
    actual_literal_mehler_series_hasDerivAt x y t ht
  rw [hV] at hF
  have hG : HasDerivAt (literalPhysicalMehlerGaussian x y) ((p/d)*G) t :=
    mehler_gaussian_deriv x y t ht
  have hquot := hF.div hG (mehler_gaussian_pos x y ht).ne'
  convert hquot using 1 <;> ring

/-- Literal normalized Hermite Mehler identity on an interval strictly
larger than the one used by the physical finite-flux heat detector. -/
theorem actual_literal_normalized_mehler_spectral_identity_on_interval
    (x y t : ℝ) (ht : t ∈ mehlerInterval) :
    literalPhysicalMehlerSeries x y t = literalPhysicalMehlerGaussian x y t := by
  let Q : ℝ → ℝ := fun r => literalPhysicalMehlerSeries x y r/literalPhysicalMehlerGaussian x y r
  have hOpen : IsOpen mehlerInterval := isOpen_Ioo
  have hCon : IsPreconnected mehlerInterval := (convex_Ioo _ _).isPreconnected
  have h0 : (0:ℝ) ∈ mehlerInterval := ⟨by have h := mehler_rho_pos; linarith,mehler_rho_pos⟩
  have hdiff : DifferentiableOn ℝ Q mehlerInterval :=
    fun r hr => (mehler_quotient_deriv_zero x y r hr).differentiableAt.differentiableWithinAt
  have hzero : mehlerInterval.EqOn (deriv Q) 0 :=
    fun r hr => (mehler_quotient_deriv_zero x y r hr).deriv
  have hEq := hOpen.is_const_of_deriv_eq_zero hCon hdiff hzero ht h0
  have he0 : Q 0 = 1 := by
    change literalPhysicalMehlerSeries x y 0/literalPhysicalMehlerGaussian x y 0 = _
    rw [mehler_series_zero,← mehler_gaussian_zero]
    exact div_self (mehler_gaussian_pos x y h0).ne'
  have htG : 0 < literalPhysicalMehlerGaussian x y t := mehler_gaussian_pos x y ht
  have hOne : literalPhysicalMehlerSeries x y t/literalPhysicalMehlerGaussian x y t = 1 :=
    hEq.trans he0
  simpa only [one_mul] using (div_eq_iff htG.ne').mp hOne

/-- The exact Mehler kernel used by the original heat detector, over the
whole parameter range needed by the result, with no prior spectral identity
as a hypothesis. -/
theorem actual_literal_normalized_mehler_spectral_identity
    (x y t : ℝ) (ht : |t| ≤ 1/2) :
    (∑' n : ℕ, osc n x*osc n y*t^n) =
      Real.exp (((-(1+t^2)*(x^2+y^2)+4*t*x*y)/2)/(1-t^2)) /
        (Real.sqrt Real.pi*Real.sqrt (1-t^2)) := by
  have ha := abs_le.mp ht
  have hI : t ∈ mehlerInterval := by
    change -(3/4:ℝ)<t ∧ t<3/4
    constructor <;> linarith only [ha.1,ha.2]
  exact actual_literal_normalized_mehler_spectral_identity_on_interval x y t hI

#print axioms LLLNormalizedHermiteOrigin.actual_normalized_mehler_coefficient_recurrence
#print axioms LLLNormalizedHermiteOrigin.actual_literal_mehler_series_hasDerivAt
#print axioms LLLNormalizedHermiteOrigin.actual_literal_mehler_series_ode
#print axioms LLLNormalizedHermiteOrigin.actual_literal_normalized_mehler_spectral_identity_on_interval
#print axioms LLLNormalizedHermiteOrigin.actual_literal_normalized_mehler_spectral_identity

end LLLNormalizedHermiteOrigin

namespace LLLNormalizedHermiteOrigin

def gramSide (M : ℕ) : ℝ := Real.sqrt (2*Real.pi*(M:ℝ))
def gramMesh (M : ℕ) : ℝ := gramSide M/(M:ℝ)

private lemma gramSide_sq (M : ℕ) : gramSide M ^ 2 = 2*Real.pi*(M:ℝ) :=
  Real.sq_sqrt (by positivity)

private lemma gramSide_pos {M : ℕ} (hM : 0 < M) : 0 < gramSide M := by
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  exact Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi*(M:ℝ))

private lemma gramMesh_pos {M : ℕ} (hM : 0 < M) : 0 < gramMesh M := by
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  exact div_pos (gramSide_pos hM) hMR

private lemma gramMesh_times_flux {M : ℕ} (hM : 0 < M) :
    gramMesh M*(M:ℝ) = gramSide M := by
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact div_mul_cancel₀ _ hMR

end LLLNormalizedHermiteOrigin

/-! Gaussian Fourier/Poisson component in the same angular convention as
    the literal Hermite sum. The positive exponential signs here are the
    inverse Fourier phases in the magnetic Weyl expansion. -/
open scoped FourierTransform
open Filter Asymptotics
namespace LLLNormalizedHermiteOrigin

private def heatAlpha (r : ℝ) : ℝ := (1-r)/(1+r)
private def heatBeta (r : ℝ) : ℝ := (1+r)/(4*(1-r))
private def heatDelta (r : ℝ) : ℝ := 1-r^2

def literalHeatWeylCharacteristic (r u v : ℝ) : ℝ :=
  Real.exp (-heatBeta r*(u^2+v^2))/(1-r)

def centeredHeatGaussian (r v x : ℝ) : ℝ :=
  literalPhysicalMehlerGaussian (x-v/2) (x+v/2) r

private lemma heat_factors {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) :
    0 < 1-r ∧ 0 < 1+r ∧ 0 < heatDelta r ∧ 0 < heatAlpha r ∧ 0 < heatBeta r := by
  have hp : 0 < 1-r := by linarith only [hr]
  have hq : 0 < 1+r := by linarith only [hr0]
  have hde : heatDelta r = (1-r)*(1+r) := by unfold heatDelta; ring
  exact ⟨hp,hq,by rw [hde]; exact mul_pos hp hq,div_pos hp hq,
    div_pos hq (mul_pos (by norm_num) hp)⟩

private lemma centered_heat_gaussian_separate {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (v x : ℝ) :
    centeredHeatGaussian r v x =
      (Real.exp (-heatBeta r*v^2)/(Real.sqrt Real.pi*Real.sqrt (heatDelta r)))*
        Real.exp (-heatAlpha r*x^2) := by
  have h := heat_factors hr0 hr
  unfold centeredHeatGaussian literalPhysicalMehlerGaussian mehlerClosedNumer mehlerClosedDenom
    heatAlpha heatBeta heatDelta
  have he :
      ((-(1+r^2)*((x-v/2)^2+(x+v/2)^2)+4*r*(x-v/2)*(x+v/2))/2)/(1-r^2) =
        -((1+r)/(4*(1-r)))*v^2 - ((1-r)/(1+r))*x^2 := by
    have hδ : 1-r^2 = (1-r)*(1+r) := by ring
    rw [hδ]
    field_simp [h.1.ne',h.2.1.ne'] <;> ring
  rw [he,sub_eq_add_neg,Real.exp_add]
  ring

private lemma heat_delta_alpha_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) :
    Real.sqrt (heatDelta r)*Real.sqrt (heatAlpha r) = 1-r := by
  have h := heat_factors hr0 hr
  have he : heatDelta r*heatAlpha r = (1-r)^2 := by
    unfold heatDelta heatAlpha
    field_simp [h.2.1.ne'] <;> ring
  rw [← Real.sqrt_mul h.2.2.1.le,he,Real.sqrt_sq_eq_abs,abs_of_nonneg h.1.le]

private lemma heat_beta_eq_inv_alpha {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) :
    heatBeta r = 1/(4*heatAlpha r) := by
  have h := heat_factors hr0 hr
  unfold heatAlpha heatBeta
  field_simp [h.1.ne',h.2.1.ne'] <;> ring

private def heatLineGaussian (b x : ℝ) : ℂ :=
  ((Real.exp (-b*x^2):ℝ):ℂ)

private theorem heat_line_gaussian_angular_transform {b : ℝ}
    (hb : 0 < b) (u : ℝ) :
    (∫ x : ℝ, Complex.exp ((-(u:ℂ))*(x:ℂ)*Complex.I)*heatLineGaussian b x) =
      ((Real.sqrt (Real.pi/b)*Real.exp (-(u^2)/(4*b)):ℝ):ℂ) := by
  have hc : 0 < ((b:ℝ):ℂ).re := by simpa only [Complex.ofReal_re] using hb
  have H := fourierIntegral_gaussian (b:=(b:ℂ)) hc (-(u:ℂ))
  have hfun (x : ℝ) :
      Complex.exp ((-(u:ℂ))*(x:ℂ)*Complex.I)*heatLineGaussian b x =
        Complex.exp (Complex.I*(-(u:ℂ))*(x:ℂ))*Complex.exp (-(b:ℂ)*(x:ℂ)^2) := by
    unfold heatLineGaussian
    rw [Complex.ofReal_exp]
    push_cast
    congr 2 <;> ring
  have hsqrt :
      (((Real.pi:ℝ):ℂ)/(b:ℂ))^(1/2:ℂ) = ((Real.sqrt (Real.pi/b):ℝ):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le) (1/2)] <;>
      push_cast <;> norm_num
  simp_rw [hfun]
  rw [H,hsqrt,Complex.ofReal_mul,Complex.ofReal_exp] <;>
    congr 2 <;> push_cast <;> ring

private theorem heat_line_gaussian_fourier {b : ℝ} (hb : 0 < b) :
    (𝓕 (heatLineGaussian b)) = fun t : ℝ =>
      ((Real.sqrt (Real.pi/b):ℝ):ℂ)*heatLineGaussian (Real.pi^2/b) t := by
  funext t
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hphase (x : ℝ) :
      Complex.exp (((-2*Real.pi*x*t:ℝ):ℂ)*Complex.I) =
        Complex.exp ((-((2*Real.pi*t:ℝ):ℂ))*(x:ℂ)*Complex.I) := by
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  rw [heat_line_gaussian_angular_transform hb]
  have he : -((2*Real.pi*t)^2)/(4*b) = -(Real.pi^2/b)*t^2 := by
    field_simp [hb.ne'] <;> ring
  rw [he,heatLineGaussian,Complex.ofReal_mul]

/-- Fourier transform of the genuine midpoint kernel, exactly in angular
variables (no (2π) hidden in (u)). -/
theorem actual_literal_heat_weyl_characteristic {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (u v : ℝ) :
    (∫ x : ℝ, ((centeredHeatGaussian r v x:ℝ):ℂ)*
      Complex.exp ((-(u:ℂ))*(x:ℂ)*Complex.I)) =
      ((literalHeatWeylCharacteristic r u v:ℝ):ℂ) := by
  have h := heat_factors hr0 hr
  let d : ℝ := Real.sqrt Real.pi*Real.sqrt (heatDelta r)
  let c : ℝ := Real.exp (-heatBeta r*v^2)/d
  have hfun (x : ℝ) :
      ((centeredHeatGaussian r v x:ℝ):ℂ)*Complex.exp ((-(u:ℂ))*(x:ℂ)*Complex.I) =
        (c:ℂ)*(Complex.exp ((-(u:ℂ))*(x:ℂ)*Complex.I)*heatLineGaussian (heatAlpha r) x) := by
    rw [centered_heat_gaussian_separate hr0 hr v,Complex.ofReal_mul]
    unfold c heatLineGaussian
    change ((Real.exp (-heatBeta r*v^2)/d:ℝ):ℂ)*
      ((Real.exp (-heatAlpha r*x^2):ℝ):ℂ)*_ = _
    ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_const_mul,heat_line_gaussian_angular_transform h.2.2.2.1,
    ← Complex.ofReal_mul]
  apply congrArg (fun x : ℝ => (x:ℂ))
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hd : 0 < Real.sqrt (heatDelta r) := Real.sqrt_pos.mpr h.2.2.1
  have ha : 0 < Real.sqrt (heatAlpha r) := Real.sqrt_pos.mpr h.2.2.2.1
  have hα := heat_beta_eq_inv_alpha hr0 hr
  have hfac :
      (Real.sqrt (Real.pi/heatAlpha r))/d = 1/(1-r) := by
    dsimp only [d]
    rw [Real.sqrt_div Real.pi_pos.le,← heat_delta_alpha_sqrt hr0 hr]
    field_simp [hp.ne',hd.ne',ha.ne'] <;> ring
  have harg : -(u^2)/(4*heatAlpha r) = -heatBeta r*u^2 := by
    rw [hα]; ring
  change (Real.exp (-heatBeta r*v^2)/d)*
    (Real.sqrt (Real.pi/heatAlpha r)*Real.exp (-(u^2)/(4*heatAlpha r))) = _
  rw [harg]
  calc
    _ = (Real.exp (-heatBeta r*v^2)*Real.exp (-heatBeta r*u^2))*
        (Real.sqrt (Real.pi/heatAlpha r)/d) := by ring
    _ = _ := by
      rw [hfac,← Real.exp_add]
      unfold literalHeatWeylCharacteristic
      congr 1 <;> ring

private theorem heat_line_gaussian_cocompact_decay {b : ℝ} (hb : 0 < b) :
    IsBigO (cocompact ℝ) (heatLineGaussian b) (fun x : ℝ => |x| ^ (-2:ℝ)) := by
  refine IsBigO.of_bound (1/b) ?_
  have he : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
    change ({0}:Set ℝ)ᶜ ∈ cocompact ℝ
    exact (isCompact_singleton : IsCompact ({0}:Set ℝ)).compl_mem_cocompact
  filter_upwards [he] with x hx
  have hsq : 0 < x^2 := sq_pos_of_ne_zero hx
  have hbx : 0 < b*x^2 := mul_pos hb hsq
  have hex : b*x^2 ≤ Real.exp (b*x^2) :=
    le_trans (by linarith) (Real.add_one_le_exp (b*x^2))
  have hpow : ‖|x| ^ (-2:ℝ)‖ = (x^2)⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change |x| ^ (-(2:ℝ)) = _
    rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs]
  rw [hpow]
  rw [heatLineGaussian,Complex.ofReal_exp,Complex.norm_exp_ofReal]
  calc
    _ = 1/Real.exp (b*x^2) := by rw [neg_mul,Real.exp_neg,one_div]
    _ ≤ 1/(b*x^2) := one_div_le_one_div_of_le hbx hex
    _ = _ := by field_simp [hb.ne',hsq.ne'] <;> ring

theorem actual_heat_line_gaussian_poisson {b : ℝ} (hb : 0 < b) (s : ℝ) :
    (∑' m : ℤ, heatLineGaussian b (s+(m:ℝ))) =
      ∑' j : ℤ, (((Real.sqrt (Real.pi/b):ℝ):ℂ)*
        heatLineGaussian (Real.pi^2/b) (j:ℝ))*
          Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(s:ℂ)) := by
  have hcont : Continuous (heatLineGaussian b) := by unfold heatLineGaussian; fun_prop
  have hb' : 0 < Real.pi^2/b := div_pos (sq_pos_of_ne_zero Real.pi_ne_zero) hb
  have hf := heat_line_gaussian_cocompact_decay hb
  have hF : IsBigO (cocompact ℝ) (𝓕 (heatLineGaussian b))
      (fun x : ℝ => |x| ^ (-2:ℝ)) := by
    rw [heat_line_gaussian_fourier hb]
    exact (heat_line_gaussian_cocompact_decay hb').const_mul_left
      ((Real.sqrt (Real.pi/b):ℝ):ℂ)
  have H := Real.tsum_eq_tsum_fourierIntegral_of_rpow_decay hcont
    (by norm_num : (1:ℝ)<2) hf hF s
  simpa only [heat_line_gaussian_fourier hb,_root_.fourier_coe_apply,
    Complex.ofReal_one,div_one] using H

#print axioms LLLNormalizedHermiteOrigin.actual_literal_heat_weyl_characteristic
#print axioms LLLNormalizedHermiteOrigin.actual_heat_line_gaussian_poisson

end LLLNormalizedHermiteOrigin

/-! The inverse Poisson formula at the original magnetic flux; no hidden
    phase loss on aliases and no scale convention imported as an axiom. -/
namespace LLLNormalizedHermiteOrigin

private lemma heat_mesh_times_side {M : ℕ} (hM : 0 < M) :
    gramMesh M*gramSide M = 2*Real.pi := by
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  calc
    _ = (gramSide M)^2/(M:ℝ) := by unfold gramMesh; ring
    _ = _ := by rw [gramSide_sq]; field_simp [hMR] <;> ring

private lemma heat_mesh_fourier {M : ℕ} (hM : 0 < M) :
    gramMesh M = (2*Real.pi)/gramSide M :=
  (eq_div_iff (gramSide_pos hM).ne').2 (heat_mesh_times_side hM)

/-- Exact inverse-direction periodization at one displacement, at the paper's
physical (a=L/M=2π/L). The frequency coefficient is (1/M), and the
midpoint phase retains the sign of (k). -/
theorem actual_periodic_heat_gaussian_poisson_at_displacement {M : ℕ}
    (hM : 0 < M) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (x v : ℝ) :
    (gramMesh M:ℂ)*(∑' m : ℤ,
      (centeredHeatGaussian r v (x+(m:ℝ)*gramSide M):ℂ)) =
      (((1/(M:ℝ):ℝ):ℂ))*(∑' j : ℤ,
        (literalHeatWeylCharacteristic r ((j:ℝ)*gramMesh M) v:ℂ)*
          Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*(x:ℂ)*Complex.I)) := by
  let L := gramSide M
  let a := gramMesh M
  let α := heatAlpha r
  let β := heatBeta r
  let b : ℝ := α*L^2
  let c : ℝ := Real.exp (-β*v^2)/(Real.sqrt Real.pi*Real.sqrt (heatDelta r))
  have h := heat_factors hr0 hr
  have hL : 0 < L := gramSide_pos hM
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hα : 0 < α := h.2.2.2.1
  have hb : 0 < b := mul_pos hα (sq_pos_of_ne_zero hL.ne')
  have ha : a = 2*Real.pi/L := heat_mesh_fourier hM
  have ha' : a = L/(M:ℝ) := rfl
  have hterm (m : ℤ) :
      (centeredHeatGaussian r v (x+(m:ℝ)*L):ℂ) =
        (c:ℂ)*heatLineGaussian b (x/L+(m:ℝ)) := by
    rw [centered_heat_gaussian_separate hr0 hr,heatLineGaussian,← Complex.ofReal_mul]
    change Complex.ofReal (c*Real.exp (-α*(x+(m:ℝ)*L)^2)) =
      Complex.ofReal (c*Real.exp (-b*(x/L+(m:ℝ))^2))
    have harg : -α*(x+(m:ℝ)*L)^2 = -b*(x/L+(m:ℝ))^2 := by
      dsimp only [b]
      field_simp [hL.ne'] <;> ring
    rw [harg]
  have hnorm : Real.sqrt (Real.pi/b) =
      Real.sqrt Real.pi/(Real.sqrt α*L) := by
    dsimp only [b]
    rw [Real.sqrt_div Real.pi_pos.le,Real.sqrt_mul hα.le,
      Real.sqrt_sq_eq_abs,abs_of_pos hL]
  have hcoeff : a*c*Real.sqrt (Real.pi/b) =
      (1/(M:ℝ))*(Real.exp (-β*v^2)/(1-r)) := by
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hd : 0 < Real.sqrt (heatDelta r) := Real.sqrt_pos.mpr h.2.2.1
    have hα' : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    rw [hnorm,ha',← heat_delta_alpha_sqrt hr0 hr]
    dsimp only [c]
    change L/(M:ℝ)*(Real.exp (-β*v^2)/(Real.sqrt Real.pi*Real.sqrt (heatDelta r)))*
      (Real.sqrt Real.pi/(Real.sqrt α*L)) =
        1/(M:ℝ)*(Real.exp (-β*v^2)/(Real.sqrt (heatDelta r)*Real.sqrt α))
    field_simp [hL.ne',hMR,hp.ne',hd.ne',hα'.ne'] <;> ring
  have hfreq (j : ℤ) : -(Real.pi^2/b)*(j:ℝ)^2 = -β*((j:ℝ)*a)^2 := by
    change -(Real.pi^2/(α*L^2))*(j:ℝ)^2 = -heatBeta r*((j:ℝ)*a)^2
    rw [ha,heat_beta_eq_inv_alpha hr0 hr]
    change -(Real.pi^2/(α*L^2))*(j:ℝ)^2 = -(1/(4*α))*((j:ℝ)*(2*Real.pi/L))^2
    field_simp [hL.ne',hα.ne'] <;> ring
  have hseriesCoeff (j : ℤ) :
      a*c*(Real.sqrt (Real.pi/b)*Real.exp (-(Real.pi^2/b)*(j:ℝ)^2)) =
        (1/(M:ℝ))*literalHeatWeylCharacteristic r ((j:ℝ)*a) v := by
    rw [← mul_assoc,hcoeff,hfreq]
    change (1/(M:ℝ))*(Real.exp (-β*v^2)/(1-r))*
      Real.exp (-β*((j:ℝ)*a)^2) =
      (1/(M:ℝ))*(Real.exp (-β*(((j:ℝ)*a)^2+v^2))/(1-r))
    have e : -β*(((j:ℝ)*a)^2+v^2) = -β*v^2 + -β*((j:ℝ)*a)^2 := by ring
    rw [e,Real.exp_add]
    ring
  have hphase (j : ℤ) :
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*((x/L:ℝ):ℂ)) =
        Complex.exp ((j:ℂ)*(a:ℂ)*(x:ℂ)*Complex.I) := by
    rw [ha]
    apply congrArg Complex.exp
    push_cast <;> ring
  let f : ℤ → ℂ := fun j =>
    ((Real.sqrt (Real.pi/b):ℂ)*heatLineGaussian (Real.pi^2/b) (j:ℝ))*
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*((x/L:ℝ):ℂ))
  calc
    _ = (a:ℂ)*(c:ℂ)*(∑' m : ℤ, heatLineGaussian b (x/L+(m:ℝ))) := by
      change (a:ℂ)*(∑' m : ℤ, ((centeredHeatGaussian r v (x+(m:ℝ)*L):ℝ):ℂ)) = _
      simp_rw [hterm]
      rw [tsum_mul_left] <;> ring
    _ = (a:ℂ)*(c:ℂ)*(∑' j : ℤ, f j) :=
      congrArg (fun z : ℂ => (a:ℂ)*(c:ℂ)*z) (actual_heat_line_gaussian_poisson hb (x/L))
    _ = _ := by
      rw [← tsum_mul_left,← tsum_mul_left]
      refine tsum_congr (fun j => ?_)
      dsimp only [f]
      rw [hphase]
      have hc' := congrArg Complex.ofReal (hseriesCoeff j)
      simp only [Complex.ofReal_mul] at hc'
      unfold heatLineGaussian
      calc
        _ = ((a:ℂ)*(c:ℂ)*((Real.sqrt (Real.pi/b):ℂ)*
            (Real.exp (-(Real.pi^2/b)*(j:ℝ)^2):ℂ)))*
              Complex.exp ((j:ℂ)*(a:ℂ)*(x:ℂ)*Complex.I) := by ring
        _ = _ := by rw [hc'] <;> ring

#print axioms LLLNormalizedHermiteOrigin.actual_periodic_heat_gaussian_poisson_at_displacement

end LLLNormalizedHermiteOrigin

namespace LLLNormalizedHermiteOrigin

private def gramCenterShift (M : ℕ) (l : Fin M) : ℤ :=
  if 2*l.val < M then 0 else 1

def gramCenteredIndex (M : ℕ) (l : Fin M) : ℤ :=
  (l.val:ℤ) - (M:ℤ)*gramCenterShift M l

def gramGridX (M : ℕ) (l : Fin M) : ℝ :=
  gramMesh M * (gramCenteredIndex M l : ℝ)

theorem literal_gram_grid_convention (M : ℕ) (l : Fin M) :
    gramGridX M l =
      gramMesh M*(if 2*l.val < M then (l.val:ℝ) else (l.val:ℝ)-(M:ℝ)) := by
  unfold gramGridX gramCenteredIndex gramCenterShift
  split <;> push_cast <;> simp_all

private def gramLinePoint (M : ℕ) (l : Fin M) (m : ℤ) : ℤ :=
  gramCenteredIndex M l + (M:ℤ)*m

private lemma gramLinePoint_eq (M : ℕ) (l : Fin M) (m : ℤ) :
    gramLinePoint M l m = (l.val:ℤ) + (M:ℤ)*(m-gramCenterShift M l) := by
  unfold gramLinePoint gramCenteredIndex
  ring

private def gramResidue {M : ℕ} (hM : 0 < M) (p : ℤ) : Fin M :=
  ⟨(p%(M:ℤ)).toNat, by
    have hz : 0 < (M:ℤ) := by exact_mod_cast hM
    have h := Int.emod_lt_of_pos p hz
    have hc := Int.toNat_of_nonneg (Int.emod_nonneg p hz.ne')
    have hb : (((p%(M:ℤ)).toNat : ℕ):ℤ) < (M:ℤ) := by
      simpa only [hc] using h
    exact_mod_cast hb⟩

private lemma gramResidue_cast {M : ℕ} (hM : 0 < M) (p : ℤ) :
    ((gramResidue hM p).val:ℤ) = p%(M:ℤ) := by
  have hz : 0 < (M:ℤ) := by exact_mod_cast hM
  exact Int.toNat_of_nonneg (Int.emod_nonneg p hz.ne')

private lemma gramLinePoint_ediv_emod {M : ℕ} (hM : 0 < M) (l : Fin M) (m : ℤ) :
    gramLinePoint M l m/(M:ℤ) = m-gramCenterShift M l ∧
      gramLinePoint M l m%(M:ℤ) = (l.val:ℤ) := by
  have hz : 0 < (M:ℤ) := by exact_mod_cast hM
  exact (Int.ediv_emod_unique hz).2
    ⟨(gramLinePoint_eq M l m).symm, Nat.cast_nonneg _, by exact_mod_cast l.isLt⟩

private def gramLineEquiv {M : ℕ} (hM : 0 < M) : (Fin M × ℤ) ≃ ℤ where
  toFun w := gramLinePoint M w.1 w.2
  invFun p := (gramResidue hM p, p/(M:ℤ) + gramCenterShift M (gramResidue hM p))
  left_inv w := by
    rcases w with ⟨l,m⟩
    have h := gramLinePoint_ediv_emod hM l m
    have hl : gramResidue hM (gramLinePoint M l m) = l := by
      apply Fin.ext
      have hz := (gramResidue_cast hM (gramLinePoint M l m)).trans h.2
      exact_mod_cast hz
    apply Prod.ext
    · exact hl
    · change gramLinePoint M l m/(M:ℤ) +
        gramCenterShift M (gramResidue hM (gramLinePoint M l m)) = m
      rw [h.1,hl] <;> omega
  right_inv p := by
    change gramLinePoint M (gramResidue hM p)
      (p/(M:ℤ) + gramCenterShift M (gramResidue hM p)) = p
    rw [gramLinePoint_eq, gramResidue_cast]
    calc
      _ = p%(M:ℤ)+(M:ℤ)*(p/(M:ℤ)) := by ring
      _ = p := Int.emod_add_mul_ediv p (M:ℤ)

private def gramImageValue (M j : ℕ) (l : Fin M) (m : ℤ) : ℝ :=
  osc j (gramGridX M l + (m:ℝ)*gramSide M)

/-- Literal normalized periodic orbital in the original real sample convention. -/
def physicalGramOrbital (M j : ℕ) (l : Fin M) : ℝ :=
  Real.sqrt (gramMesh M)*(∑' m : ℤ, gramImageValue M j l m)

private def highGridWeight (x : ℝ) : ℝ := 1/(1+x^2)

private lemma highGridWeight_nonneg (x : ℝ) : 0 ≤ highGridWeight x := by
  unfold highGridWeight
  positivity

private lemma highGridWeight_le_one (x : ℝ) : highGridWeight x ≤ 1 := by
  unfold highGridWeight
  exact (div_le_iff₀ (by positivity : 0 < 1+x^2)).2 (by nlinarith [sq_nonneg x])

private lemma highGridWeight_le_of_abs_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ |y|) :
    highGridWeight y ≤ highGridWeight x := by
  have hs : x^2 ≤ y^2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ hx (abs_nonneg y)).2 h)
  unfold highGridWeight
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hs 1)

private lemma highGridWeight_le_soft {x : ℝ} (h : 0 ≤ x) :
    highGridWeight x ≤ 2/(1+x)^2 := by
  unfold highGridWeight
  refine (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_
  nlinarith only [sq_nonneg (x-1)]

private def highTelCore (b : ℝ) (n : ℕ) : ℝ := (1+b*(n:ℝ))⁻¹
private def highTelDifference (b : ℝ) (n : ℕ) : ℝ :=
  highTelCore b n - highTelCore b (n+1)

private lemma highTelDifference_eq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    highTelDifference b n = b/((1+b*(n:ℝ))*(1+b*((n+1:ℕ):ℝ))) := by
  let u : ℝ := 1+b*(n:ℝ)
  let v : ℝ := 1+b*((n+1:ℕ):ℝ)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hd : v-u = b := by
    dsimp [v,u]
    push_cast
    ring
  change u⁻¹-v⁻¹ = b/(u*v)
  calc
    _ = (v-u)/(u*v) := by field_simp [hu.ne',hv.ne'] <;> ring
    _ = _ := by rw [hd]

private lemma highTelDifference_nonneg {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 ≤ highTelDifference b n := by
  rw [highTelDifference_eq hb]
  positivity

private lemma highTelDifference_range (b : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, highTelDifference b n) =
      highTelCore b 0 - highTelCore b N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change highTelCore b 0-highTelCore b N +
        (highTelCore b N - highTelCore b (N+1)) = _
      ring

private lemma highTelDifference_summable {b : ℝ} (hb : 0 < b) :
    Summable (highTelDifference b) ∧ (∑' n : ℕ, highTelDifference b n) ≤ 1 := by
  have hN (N : ℕ) : (∑ n ∈ Finset.range N, highTelDifference b n) ≤ 1 := by
    rw [highTelDifference_range]
    have h0 : highTelCore b 0 = 1 := by simp [highTelCore]
    have hN : 0 ≤ highTelCore b N := by unfold highTelCore; positivity
    linarith only [h0,hN]
  exact ⟨summable_of_sum_range_le (highTelDifference_nonneg hb) hN,
    Real.tsum_le_of_sum_range_le (highTelDifference_nonneg hb) hN⟩

private lemma high_weight_at_positive_mesh {b : ℝ} (hb : 0 < b) (n : ℕ) :
    highGridWeight (b*((n:ℝ)+1)) ≤ (2/b)*highTelDifference b n := by
  let u : ℝ := 1+b*(n:ℝ)
  let v : ℝ := 1+b*((n:ℝ)+1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : u ≤ v := by dsimp [u,v]; linarith only [hb]
  have hd : highTelDifference b n = b/(u*v) := by
    simpa only [u,v,Nat.cast_add,Nat.cast_one] using highTelDifference_eq hb n
  calc
    _ ≤ 2/v^2 := highGridWeight_le_soft (by positivity)
    _ = 2/(v*v) := by rw [pow_two]
    _ ≤ 2/(u*v) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hu hv)
      (mul_le_mul_of_nonneg_right huv hv.le)
    _ = _ := by rw [hd]; field_simp [hb.ne',hu.ne',hv.ne'] <;> ring

private lemma high_weight_one_sided {b : ℝ} (hb : 0 < b) (y : ℕ → ℝ)
    (hy : ∀ n : ℕ, b*((n:ℝ)+1) ≤ |y n|) :
    Summable (fun n => highGridWeight (y n)) ∧ (∑' n : ℕ, highGridWeight (y n)) ≤ 2/b := by
  have hd := highTelDifference_summable hb
  have coef : 0 ≤ (2:ℝ)/b := by positivity
  have hp (n : ℕ) : highGridWeight (y n) ≤ (2/b)*highTelDifference b n :=
    (highGridWeight_le_of_abs_le (by positivity) (hy n)).trans (high_weight_at_positive_mesh hb n)
  have hmaj := hd.1.mul_left (2/b)
  have hs : Summable (fun n => highGridWeight (y n)) :=
    Summable.of_nonneg_of_le (fun n => highGridWeight_nonneg _) hp hmaj
  refine ⟨hs, (hs.tsum_le_tsum hp hmaj).trans ?_⟩
  rw [tsum_mul_left]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd.2 coef

private lemma high_weight_two_sided {b : ℝ} (hb : 0 < b) (y : ℤ → ℝ)
    (hp : ∀ n : ℕ, b*((n:ℝ)+1) ≤ |y ((n:ℤ)+1)|)
    (hn : ∀ n : ℕ, b*((n:ℝ)+1) ≤ |y (-((n:ℤ)+1))|) :
    Summable (fun p => highGridWeight (y p)) ∧
      (∑' p : ℤ, highGridWeight (y p)) ≤ highGridWeight (y 0) + 4/b := by
  let f : ℤ → ℝ := fun p => highGridWeight (y p)
  have hps := high_weight_one_sided hb (fun n : ℕ => y ((n:ℤ)+1)) hp
  have hns := high_weight_one_sided hb (fun n : ℕ => y (-((n:ℤ)+1))) hn
  have hpos : Summable (fun n : ℕ => f (n:ℤ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => f (n:ℤ)) 1).1
      (by simpa only [f,Nat.cast_add,Nat.cast_one] using hps.1)
  have hneg : Summable (fun n : ℕ => f (-((n:ℤ)+1))) := hns.1
  refine ⟨hpos.of_nat_of_neg_add_one hneg, ?_⟩
  change (∑' p : ℤ, f p) ≤ f 0 + 4/b
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  change f 0 + (∑' n : ℕ, f ((n:ℤ)+1)) + (∑' n : ℕ, f (-((n:ℤ)+1))) ≤ f 0 + 4/b
  have hpb : (∑' n : ℕ, f ((n:ℤ)+1)) ≤ 2/b := hps.2
  have hnb : (∑' n : ℕ, f (-((n:ℤ)+1))) ≤ 2/b := hns.2
  have hs : (2:ℝ)/b + 2/b = 4/b := by ring
  linarith only [hpb,hnb,hs]

private lemma high_int_pos_abs (n : ℕ) : |((((n:ℤ)+1 : ℤ):ℝ))| = (n:ℝ)+1 := by
  push_cast
  exact abs_of_nonneg (by positivity)

private lemma high_int_neg_abs (n : ℕ) : |((-((n:ℤ)+1):ℤ):ℝ)| = (n:ℝ)+1 := by
  simpa only [Int.cast_neg,abs_neg] using high_int_pos_abs n

private lemma high_centered_abs {M : ℕ} (hM : 0 < M) (l : Fin M) :
    |gramGridX M l| ≤ gramSide M/2 := by
  have hML : (l.val:ℝ) < (M:ℝ) := by exact_mod_cast l.isLt
  have h₀ : 0 ≤ (l.val:ℝ) := Nat.cast_nonneg _
  have hM₀ : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have hlocal :
      |(if 2*l.val < M then (l.val:ℝ) else (l.val:ℝ)-(M:ℝ))| ≤ (M:ℝ)/2 := by
    rw [abs_le]
    by_cases h : 2*l.val < M
    · simp only [if_pos h]
      have h' : 2*(l.val:ℝ) < (M:ℝ) := by exact_mod_cast h
      constructor <;> linarith only [h',h₀,hM₀]
    · simp only [if_neg h]
      have h' : (M:ℝ) ≤ 2*(l.val:ℝ) := by exact_mod_cast (Nat.le_of_not_lt h)
      constructor <;> linarith only [h',hML,hM₀]
  calc
    _ = gramMesh M * |(if 2*l.val < M then (l.val:ℝ) else (l.val:ℝ)-(M:ℝ))| := by
      rw [literal_gram_grid_convention,abs_mul,abs_of_pos (gramMesh_pos hM)]
    _ ≤ gramMesh M*((M:ℝ)/2) := mul_le_mul_of_nonneg_left hlocal (gramMesh_pos hM).le
    _ = _ := by rw [← gramMesh_times_flux hM]; ring

private lemma high_image_lower_abs {L x : ℝ} (hL : 0 < L) (hx : |x| ≤ L/2)
    (m : ℤ) (n : ℕ) (hm : |(m:ℝ)| = (n:ℝ)+1) :
    (L/2)*((n:ℝ)+1) ≤ |x+(m:ℝ)*L| := by
  have htri := abs_add_le (x+(m:ℝ)*L) (-x)
  have he : x+(m:ℝ)*L+(-x)=(m:ℝ)*L := by ring
  rw [he,abs_neg,abs_mul,abs_of_pos hL,hm] at htri
  have hnon : 0 ≤ (n:ℝ)*L := by positivity
  nlinarith only [htri,hx,hnon]

private def highImageWeight (M : ℕ) (l : Fin M) (m : ℤ) : ℝ :=
  highGridWeight (gramGridX M l + (m:ℝ)*gramSide M)

private def highImageMass (M : ℕ) (l : Fin M) : ℝ := ∑' m : ℤ, highImageWeight M l m

private lemma high_image_mass {M : ℕ} (hM : 0 < M) (l : Fin M) :
    Summable (highImageWeight M l) ∧ highImageMass M l ≤ 1+8/gramSide M := by
  have hL := gramSide_pos hM
  have hx := high_centered_abs hM l
  have h := high_weight_two_sided (show 0 < gramSide M/2 by positivity)
    (fun m : ℤ => gramGridX M l + (m:ℝ)*gramSide M)
    (fun n => high_image_lower_abs hL hx _ n (high_int_pos_abs n))
    (fun n => high_image_lower_abs hL hx _ n (high_int_neg_abs n))
  have h' : highImageMass M l ≤ highGridWeight (gramGridX M l) + 4/(gramSide M/2) := by
    simpa only [highImageMass,highImageWeight,Int.cast_zero,zero_mul,add_zero] using h.2
  refine ⟨h.1,h'.trans ?_⟩
  have heq : (4:ℝ)/(gramSide M/2) = 8/gramSide M := by field_simp [hL.ne'] <;> ring
  rw [heq]
  exact add_le_add_right (highGridWeight_le_one _) _

private lemma high_literal_image_abs_majorant {M : ℕ} (hM : 0 < M) (j : ℕ) (l : Fin M) :
    Summable (fun m : ℤ => |gramImageValue M j l m|) ∧
      |physicalGramOrbital M j l| ≤
        Real.sqrt (gramMesh M) * (18*((j:ℝ)+1)^2) * highImageMass M l := by
  let y := gramImageValue M j l
  let w := highImageWeight M l
  let C : ℝ := 18*((j:ℝ)+1)^2
  have hdom (m : ℤ) : |y m| ≤ C*w m := by
    simpa only [y,w,gramImageValue,highImageWeight,highGridWeight,div_eq_mul_inv,one_mul,C]
      using actual_oscillator_weighted_polynomial_envelope j
        (gramGridX M l + (m:ℝ)*gramSide M)
  have hw := (high_image_mass hM l).1.mul_left C
  have hs : Summable (fun m : ℤ => |y m|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom hw
  have hn : Summable (fun m : ℤ => ‖y m‖) := by simpa only [Real.norm_eq_abs] using hs
  have ha : |(∑' m : ℤ, y m)| ≤ C*highImageMass M l := by
    calc
      _ ≤ ∑' m : ℤ, |y m| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
      _ ≤ ∑' m : ℤ, C*w m := hs.tsum_le_tsum hdom hw
      _ = _ := tsum_mul_left
  refine ⟨hs, ?_⟩
  change |Real.sqrt (gramMesh M) * (∑' m : ℤ, y m)| ≤
    Real.sqrt (gramMesh M)*C*highImageMass M l
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)

private lemma high_poly_times_two_thirds_le (j : ℕ) :
    ((j:ℝ)+1)^4*(2/3:ℝ)^j ≤ 10000 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      by_cases h : j+1 ≤ 9
      · have ht : (((j+1:ℕ):ℝ)+1) ≤ 10 := by
          exact_mod_cast (show j+1+1≤10 by omega)
        have hq : (2/3:ℝ)^(j+1) ≤ 1 :=
          by simpa only [one_pow] using
            pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 1) (j+1)
        calc
          _ ≤ (10:ℝ)^4*(2/3:ℝ)^(j+1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 4) (by positivity)
          _ ≤ (10:ℝ)^4*1 := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = _ := by norm_num
      · have hJ : (9:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 9≤j by omega)
        have hR : (j:ℝ)+2 ≤ (11/10:ℝ)*((j:ℝ)+1) := by linarith only [hJ]
        calc
          _ = ((j:ℝ)+2)^4*((2/3:ℝ)^j*(2/3)) := by
            push_cast
            rw [pow_succ (2/3:ℝ) j]
            ring
          _ ≤ ((11/10:ℝ)*((j:ℝ)+1))^4*((2/3:ℝ)^j*(2/3)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR 4) (by positivity)
          _ = ((11/10:ℝ)^4*(2/3))*(((j:ℝ)+1)^4*(2/3:ℝ)^j) := by ring
          _ ≤ 1*(((j:ℝ)+1)^4*(2/3:ℝ)^j) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := one_mul _
          _ ≤ _ := ih

private lemma high_poly_times_ratio {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (j : ℕ) :
    ((j:ℝ)+1)^4*r^j ≤ 10000*(3/4:ℝ)^j := by
  calc
    _ ≤ ((j:ℝ)+1)^4*(1/2:ℝ)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr j) (by positivity)
    _ = ((j:ℝ)+1)^4*((2/3:ℝ)*(3/4:ℝ))^j := by norm_num
    _ = (((j:ℝ)+1)^4*(2/3:ℝ)^j)*(3/4:ℝ)^j := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (high_poly_times_two_thirds_le j) (by positivity)

def literalPhysicalOmittedDetector (M J : ℕ) (r : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  fun l l' => ∑' n : ℕ, r^(J+n)*
    (physicalGramOrbital M (J+n) l*physicalGramOrbital M (J+n) l')

end LLLNormalizedHermiteOrigin

/-! Literal full heat detector before Poisson. The deposited high-mode
coefficient prefix and actual normalized Mehler theorem are both used. -/

namespace LLLNormalizedHermiteOrigin

private def heatImageCoordinate (M : ℕ) (l : Fin M) (m : ℤ) : ℝ :=
  gramGridX M l+(m:ℝ)*gramSide M

private def heatImageProduct (M : ℕ) (r : ℝ) (l l' : Fin M)
    (p : ℕ × (ℤ × ℤ)) : ℝ :=
  r^p.1*(gramImageValue M p.1 l p.2.1*gramImageValue M p.1 l' p.2.2)

private lemma heat_image_value_le_weight (M j : ℕ) (l : Fin M) (m : ℤ) :
    |gramImageValue M j l m| ≤ (18*((j:ℝ)+1)^2)*highImageWeight M l m := by
  simpa only [gramImageValue,heatImageCoordinate,highImageWeight,highGridWeight,div_eq_mul_inv,one_mul]
    using actual_oscillator_weighted_polynomial_envelope j (heatImageCoordinate M l m)

private lemma heat_image_product_abs_summable {M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    Summable (fun p => |heatImageProduct M r l l' p|) := by
  let c : ℕ → ℝ := fun j => (18*((j:ℝ)+1)^2)^2*r^j
  let w := highImageWeight M l
  let w' := highImageWeight M l'
  have h0 (j : ℕ) : 0 ≤ c j := mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)
  have hc (j : ℕ) : c j ≤ (324*10000)*(3/4:ℝ)^j := by
    calc
      _ = 324*(((j:ℝ)+1)^4*r^j) := by dsimp only [c]; ring
      _ ≤ 324*(10000*(3/4:ℝ)^j) :=
        mul_le_mul_of_nonneg_left (high_poly_times_ratio hr0 hr j) (by norm_num)
      _ = _ := by ring
  have hgeo := (summable_geometric_of_abs_lt_one (by norm_num : |(3/4:ℝ)|<1)).mul_left
    (324*10000:ℝ)
  have hcS : Summable c := Summable.of_nonneg_of_le h0 hc hgeo
  have hw : 0 ≤ w := fun _ => highGridWeight_nonneg _
  have hw' : 0 ≤ w' := fun _ => highGridWeight_nonneg _
  have hpair : Summable (fun p : ℤ × ℤ => w p.1*w' p.2) :=
    (high_image_mass hM l).1.mul_of_nonneg (high_image_mass hM l').1 hw hw'
  have hB : Summable (fun p : ℕ × (ℤ × ℤ) => c p.1*(w p.2.1*w' p.2.2)) :=
    hcS.mul_of_nonneg hpair h0 (fun p => mul_nonneg (hw p.1) (hw' p.2))
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hB
  intro p
  let H : ℝ := 18*((p.1:ℝ)+1)^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hd := mul_le_mul (heat_image_value_le_weight M p.1 l p.2.1)
    (heat_image_value_le_weight M p.1 l' p.2.2)
    (abs_nonneg _) (mul_nonneg hH (hw p.2.1))
  unfold heatImageProduct
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr0 _)]
  calc
    _ ≤ r^p.1*((H*w p.2.1)*(H*w' p.2.2)) :=
      mul_le_mul_of_nonneg_left hd (pow_nonneg hr0 _)
    _ = _ := by dsimp only [H,c]; ring

private lemma heat_periodic_rank_one_summation {M : ℕ} (hM : 0 < M)
    (j : ℕ) (r : ℝ) (l l' : Fin M) :
    r^j*(physicalGramOrbital M j l*physicalGramOrbital M j l') =
      gramMesh M*(∑' p : ℤ × ℤ, heatImageProduct M r l l' (j,p)) := by
  let f := gramImageValue M j l
  let g := gramImageValue M j l'
  have hf : Summable (fun m => ‖f m‖) := by
    simpa only [f,Real.norm_eq_abs] using (high_literal_image_abs_majorant hM j l).1
  have hg : Summable (fun m => ‖g m‖) := by
    simpa only [g,Real.norm_eq_abs] using (high_literal_image_abs_majorant hM j l').1
  have hsqa : Real.sqrt (gramMesh M)*Real.sqrt (gramMesh M) = gramMesh M := by
    rw [← pow_two,Real.sq_sqrt (gramMesh_pos hM).le]
  calc
    _ = (Real.sqrt (gramMesh M)*Real.sqrt (gramMesh M))*
        (r^j*((∑' m : ℤ, f m)*(∑' m : ℤ, g m))) := by
      unfold physicalGramOrbital
      change r^j*((Real.sqrt (gramMesh M)*(∑' m : ℤ, f m))*
        (Real.sqrt (gramMesh M)*(∑' m : ℤ, g m))) = _
      ring
    _ = _ := by
      rw [hsqa,tsum_mul_tsum_of_summable_norm hf hg,← tsum_mul_left] <;> rfl

/-- The actual (uncut) periodic rank-one spectral detector equals the double
periodization of the literal Mehler Gaussian; all the exchanged sums are
absolutely summable with the already checked polynomial envelope. -/
theorem actual_periodic_heat_detector_double_periodization {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    literalPhysicalOmittedDetector M 0 r l l' =
      gramMesh M*(∑' p : ℤ × ℤ,
        literalPhysicalMehlerGaussian (heatImageCoordinate M l p.1)
          (heatImageCoordinate M l' p.2) r) := by
  let F := heatImageProduct M r l l'
  have hF : Summable F := (by
    simpa only [F,Real.norm_eq_abs] using heat_image_product_abs_summable hM hr0 hr l l'
        : Summable (fun p => ‖F p‖)).of_norm
  have hh : |r| ≤ 1/2 := by simpa only [abs_of_nonneg hr0] using hr
  have hinner (p : ℤ × ℤ) :
      (∑' j : ℕ, F (j,p)) =
        literalPhysicalMehlerGaussian (heatImageCoordinate M l p.1)
          (heatImageCoordinate M l' p.2) r := by
    calc
      _ = ∑' j : ℕ, osc j (heatImageCoordinate M l p.1)*
          osc j (heatImageCoordinate M l' p.2)*r^j := by
        apply tsum_congr
        intro j
        dsimp only [F,heatImageProduct,gramImageValue,heatImageCoordinate]
        ring
      _ = _ := actual_literal_normalized_mehler_spectral_identity
        (heatImageCoordinate M l p.1) (heatImageCoordinate M l' p.2) r hh
  calc
    _ = gramMesh M*(∑' j : ℕ, ∑' p : ℤ × ℤ, F (j,p)) := by
      simp only [literalPhysicalOmittedDetector,zero_add]
      simp_rw [heat_periodic_rank_one_summation hM]
      rw [tsum_mul_left] <;> rfl
    _ = gramMesh M*(∑' p : ℤ × ℤ, ∑' j : ℕ, F (j,p)) := by
      have he : Function.uncurry (fun (j : ℕ) (p : ℤ × ℤ) => F (j,p)) = F := by
        funext p
        cases p
        rfl
      have hFu : Summable (Function.uncurry (fun (j : ℕ) (p : ℤ × ℤ) => F (j,p))) := he.symm ▸ hF
      exact congrArg (fun x : ℝ => gramMesh M*x)
        (Summable.tsum_comm (f:=fun j p => F (j,p)) hFu).symm
    _ = _ := by simp only [hinner]

#print axioms LLLNormalizedHermiteOrigin.actual_periodic_heat_detector_double_periodization

end LLLNormalizedHermiteOrigin

/-! Tight reassembly on the actual magnetic grid. The shift class is
    parameterized by the *centered* row and column representatives. This
    cleanly retains sign-changing phases when a displacement is shifted
    by a full magnetic period. -/
namespace LLLNormalizedHermiteOrigin

private def heatPairKernel (M : ℕ) (r : ℝ) (l l' : Fin M) (p : ℤ × ℤ) : ℝ :=
  literalPhysicalMehlerGaussian (heatImageCoordinate M l p.1)
    (heatImageCoordinate M l' p.2) r

private lemma heat_pair_kernel_image_summable {M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    Summable (fun p : ℤ × ℤ => |heatPairKernel M r l l' p|) := by
  let F := heatImageProduct M r l l'
  have hF : Summable (fun p => |F p|) := heat_image_product_abs_summable hM hr0 hr l l'
  have hswap : Summable (fun p : (ℤ × ℤ) × ℕ => |F (p.2,p.1)|) := hF.prod_symm
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) hswap.prod
  have hh : |r| ≤ 1/2 := by simpa only [abs_of_nonneg hr0] using hr
  have e : (∑' j : ℕ, F (j,p)) = heatPairKernel M r l l' p := by
    calc
      _ = ∑' j : ℕ, osc j (heatImageCoordinate M l p.1)*
          osc j (heatImageCoordinate M l' p.2)*r^j := by
        apply tsum_congr
        intro j
        dsimp only [F,heatImageProduct,gramImageValue,heatImageCoordinate]
        ring
      _ = _ := actual_literal_normalized_mehler_spectral_identity
        (heatImageCoordinate M l p.1) (heatImageCoordinate M l' p.2) r hh
  rw [← e]
  have hs : Summable (fun j : ℕ => ‖F (j,p)‖) := by
    simpa only [Real.norm_eq_abs] using hswap.prod_factor p
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs

private def heatImagesDisplacementEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.2+p.1)
  invFun q := (q.2-q.1,q.1)
  left_inv p := by rcases p with ⟨t,m⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv q := by rcases q with ⟨m,n⟩; apply Prod.ext <;> dsimp <;> omega

def literalHeatCenteredShift (M : ℕ) (l l' : Fin M) (t : ℤ) : ℤ :=
  gramCenteredIndex M l' - gramCenteredIndex M l + (M:ℤ)*t

/-- The exact (k mod M) classes for the literal clock/shift row. The
    choices of centered coordinates affect the lift, not the modular
    condition or the midpoint character. -/
def actual_heat_centered_shift_class {M : ℕ} (hM : 0 < M) (l l' : Fin M) :
    ℤ ≃ {k : ℤ // gramResidue hM ((l.val:ℤ)+k) = l'} := by
  let e := gramLineEquiv hM
  let g := gramCenterShift M l
  have hline (t : ℤ) :
      (l.val:ℤ)+literalHeatCenteredShift M l l' t = gramLinePoint M l' (t+g) := by
    change (l.val:ℤ)+literalHeatCenteredShift M l l' t =
      gramCenteredIndex M l'+(M:ℤ)*(t+gramCenterShift M l)
    simp only [literalHeatCenteredShift,gramCenteredIndex]
    ring
  refine {
    toFun := fun t => ⟨literalHeatCenteredShift M l l' t, ?_⟩
    invFun := fun k => (e.symm ((l.val:ℤ)+(k:ℤ))).2-g
    left_inv := ?_
    right_inv := ?_ }
  · rw [hline]
    change (e.symm (e (l',_))).1 = l'
    rw [e.symm_apply_apply]
  · intro t
    change (e.symm ((l.val:ℤ)+literalHeatCenteredShift M l l' t)).2-g=t
    rw [hline]
    change (e.symm (e (l',t+g))).2-g=t
    rw [e.symm_apply_apply]
    omega
  · intro k
    apply Subtype.ext
    let p := (l.val:ℤ)+(k:ℤ)
    have hl : (e.symm p).1 = l' := k.property
    have hEq : gramLinePoint M l' (e.symm p).2 = p := by
      change e (l',(e.symm p).2) = p
      rw [← hl]
      exact e.apply_symm_apply p
    have hg := hline ((e.symm p).2-g)
    have hh : ((e.symm p).2-g)+g = (e.symm p).2 := by omega
    rw [hh,hEq] at hg
    change literalHeatCenteredShift M l l' ((e.symm p).2-g) = (k:ℤ)
    have hadd : (l.val:ℤ)+literalHeatCenteredShift M l l' ((e.symm p).2-g) =
        (l.val:ℤ)+(k:ℤ) := hg
    exact add_left_cancel hadd

def literalHeatDisplacement (M : ℕ) (l l' : Fin M) (t : ℤ) : ℝ :=
  (literalHeatCenteredShift M l l' t:ℝ)*gramMesh M

private lemma heat_lift_actual_coordinate {M : ℕ} (hM : 0 < M)
    (l l' : Fin M) (t m : ℤ) :
    heatImageCoordinate M l' (m+t) =
      gramGridX M l + literalHeatDisplacement M l l' t + (m:ℝ)*gramSide M := by
  unfold heatImageCoordinate literalHeatDisplacement literalHeatCenteredShift gramGridX
  push_cast
  calc
    _ = gramMesh M*(gramCenteredIndex M l':ℝ)+
        (m:ℝ)*gramSide M + (t:ℝ)*(gramMesh M*(M:ℝ)) := by
      rw [gramMesh_times_flux hM] <;> ring
    _ = _ := by ring

private lemma heat_pair_kernel_at_displacement {M : ℕ} (hM : 0 < M)
    (r : ℝ) (l l' : Fin M) (t m : ℤ) :
    heatPairKernel M r l l' (heatImagesDisplacementEquiv (t,m)) =
      centeredHeatGaussian r (literalHeatDisplacement M l l' t)
        (gramGridX M l+literalHeatDisplacement M l l' t/2+(m:ℝ)*gramSide M) := by
  change literalPhysicalMehlerGaussian (heatImageCoordinate M l m)
    (heatImageCoordinate M l' (m+t)) r = _
  rw [heat_lift_actual_coordinate hM l l']
  unfold centeredHeatGaussian heatImageCoordinate
  congr 1 <;> ring

/-- Every literal complex matrix entry of the full torus detector is
    the magnetic Weyl sum organized by its exact residue class of k.
    No truncation in the oscillator, image, or frequency sums. -/
theorem actual_periodic_heat_detector_weyl_row {M : ℕ} (hM : 0 < M) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    (literalPhysicalOmittedDetector M 0 r l l':ℂ) =
      (((1/(M:ℝ):ℝ):ℂ))*(∑' t : ℤ, ∑' j : ℤ,
        (literalHeatWeylCharacteristic r ((j:ℝ)*gramMesh M)
          (literalHeatDisplacement M l l' t):ℂ)*
            Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*
              ((gramGridX M l+literalHeatDisplacement M l l' t/2:ℝ):ℂ)*Complex.I)) := by
  let K : ℤ × ℤ → ℝ := heatPairKernel M r l l'
  let C : ℤ × ℤ → ℂ := fun p => (K p:ℂ)
  have hK : Summable K := (by
    simpa only [K,Real.norm_eq_abs] using heat_pair_kernel_image_summable hM hr0 hr l l'
       : Summable (fun p => ‖K p‖)).of_norm
  have hC0 := Complex.ofRealCLM.hasSum hK.hasSum
  have hCsum : (∑' p, C p) = ((∑' p, K p:ℝ):ℂ) := hC0.tsum_eq
  have hC : Summable C := hC0.summable
  let e := heatImagesDisplacementEquiv
  have hE : Summable (fun p => C (e p)) := e.summable_iff.mpr hC
  let D : ℤ → ℤ → ℂ := fun t j =>
    (literalHeatWeylCharacteristic r ((j:ℝ)*gramMesh M)
      (literalHeatDisplacement M l l' t):ℂ)*Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*
      ((gramGridX M l+literalHeatDisplacement M l l' t/2:ℝ):ℂ)*Complex.I)
  have hrow (t : ℤ) :
      (gramMesh M:ℂ)*(∑' m : ℤ, C (e (t,m))) =
        (((1/(M:ℝ):ℝ):ℂ))*(∑' j : ℤ, D t j) := by
    simpa only [C,K,e,D,heat_pair_kernel_at_displacement hM]
      using actual_periodic_heat_gaussian_poisson_at_displacement hM hr0 hr
        (gramGridX M l+literalHeatDisplacement M l l' t/2)
        (literalHeatDisplacement M l l' t)
  calc
    _ = (gramMesh M:ℂ)*(∑' p, C p) := by
      rw [hCsum,← Complex.ofReal_mul]
      exact congrArg Complex.ofReal
        (actual_periodic_heat_detector_double_periodization hM hr0 hr l l')
    _ = (gramMesh M:ℂ)*(∑' p, C (e p)) := congrArg _ (e.tsum_eq C).symm
    _ = (∑' t : ℤ, (gramMesh M:ℂ)*(∑' m : ℤ, C (e (t,m)))) := by
      rw [hE.tsum_prod,tsum_mul_left]
    _ = (∑' t : ℤ, (((1/(M:ℝ):ℝ):ℂ))*(∑' j : ℤ, D t j)) := tsum_congr hrow
    _ = _ := by rw [tsum_mul_left] <;> rfl

#print axioms LLLNormalizedHermiteOrigin.actual_heat_centered_shift_class
#print axioms LLLNormalizedHermiteOrigin.actual_periodic_heat_detector_weyl_row

end LLLNormalizedHermiteOrigin

/-! Unfolding the exact residue-class row into the paper's full complex Weyl
series. Absolute Gaussian summability makes the index change valid. -/
namespace LLLNormalizedHermiteOrigin

def literalPhysicalHeatWeylAtom {M : ℕ} (hM : 0 < M) (j k : ℤ) :
    Matrix (Fin M) (Fin M) ℂ := fun l l' =>
  if gramResidue hM ((l.val:ℤ)+k) = l' then
    Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*
      ((gramGridX M l+(k:ℝ)*gramMesh M/2:ℝ):ℂ)*Complex.I)
  else 0

private lemma heat_line_gaussian_int_sum {b : ℝ} (hb : 0 < b) :
    Summable (fun j : ℤ => Real.exp (-b*(j:ℝ)^2)) := by
  have H := (heat_line_gaussian_cocompact_decay hb).norm_left.comp_tendsto
    Int.tendsto_coe_cofinite
  have hs := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) H
  simpa only [Function.comp_apply,heatLineGaussian,Complex.ofReal_exp,Complex.norm_exp_ofReal]
    using hs

private lemma heat_clock_phase_unit {M : ℕ} (l : Fin M) (j k : ℤ) :
    ‖Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*
      ((gramGridX M l+(k:ℝ)*gramMesh M/2:ℝ):ℂ)*Complex.I)‖ = 1 := by
  have e :
      (j:ℂ)*(gramMesh M:ℂ)*
        ((gramGridX M l+(k:ℝ)*gramMesh M/2:ℝ):ℂ)*Complex.I =
      ((((j:ℝ)*gramMesh M*(gramGridX M l+(k:ℝ)*gramMesh M/2):ℝ):ℂ))*Complex.I := by
    push_cast <;> rfl
  rw [e,Complex.norm_exp,Complex.mul_re]
  simp

/-- Absolute summability of exactly the matrix-entry summands, including all
    integer repetitions of a magnetic Weyl class. -/
theorem actual_periodic_heat_weyl_absolute_entries {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    Summable (fun p : ℤ × ℤ => ‖
      (literalHeatWeylCharacteristic r ((p.1:ℝ)*gramMesh M)
        ((p.2:ℝ)*gramMesh M):ℂ)*literalPhysicalHeatWeylAtom hM p.1 p.2 l l'‖) := by
  let a := gramMesh M
  let g : ℤ → ℝ := fun j => Real.exp (-(heatBeta r*a^2)*(j:ℝ)^2)
  have hp := heat_factors hr0 hr
  have hb : 0 < heatBeta r*a^2 :=
    mul_pos hp.2.2.2.2 (sq_pos_of_ne_zero (gramMesh_pos hM).ne')
  have h0 (j : ℤ) : 0 ≤ g j := (Real.exp_pos _).le
  have hg : Summable g := heat_line_gaussian_int_sum hb
  have hmajor : Summable (fun p : ℤ × ℤ => (1/(1-r))*(g p.1*g p.2)) :=
    (hg.mul_of_nonneg hg h0 h0).mul_left _
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hmajor
  intro p
  have hχ : 0 ≤ literalHeatWeylCharacteristic r ((p.1:ℝ)*a) ((p.2:ℝ)*a) :=
    div_nonneg (Real.exp_pos _).le hp.1.le
  have hcoef :
      literalHeatWeylCharacteristic r ((p.1:ℝ)*a) ((p.2:ℝ)*a) =
        (1/(1-r))*(g p.1*g p.2) := by
    have harg :
      -heatBeta r*(((p.1:ℝ)*a)^2+((p.2:ℝ)*a)^2) =
        -(heatBeta r*a^2)*(p.1:ℝ)^2 + -(heatBeta r*a^2)*(p.2:ℝ)^2 := by ring
    unfold literalHeatWeylCharacteristic
    rw [harg,Real.exp_add]
    unfold g
    ring
  rw [norm_mul,Complex.norm_of_nonneg hχ,hcoef]
  refine mul_le_of_le_one_right (mul_nonneg (div_nonneg zero_le_one hp.1.le)
    (mul_nonneg (h0 _) (h0 _))) ?_
  unfold literalPhysicalHeatWeylAtom
  split
  · rw [heat_clock_phase_unit]
  · simp

/-- The full physical torus Weyl identity, with the actual normalized
    periodized rank-one detector on the left and the ungrouped `ℤ²`
    Weyl series on the right. -/
theorem actual_periodic_heat_detector_weyl_identity {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (l l' : Fin M) :
    (literalPhysicalOmittedDetector M 0 r l l':ℂ) =
      (((1/(M:ℝ):ℝ):ℂ))*(∑' p : ℤ × ℤ,
        (literalHeatWeylCharacteristic r ((p.1:ℝ)*gramMesh M)
          ((p.2:ℝ)*gramMesh M):ℂ)*literalPhysicalHeatWeylAtom hM p.1 p.2 l l') := by
  classical
  let S : Set ℤ := {k | gramResidue hM ((l.val:ℤ)+k) = l'}
  let e := actual_heat_centered_shift_class hM l l'
  let phase : ℤ → ℤ → ℂ := fun k j =>
    (literalHeatWeylCharacteristic r ((j:ℝ)*gramMesh M) ((k:ℝ)*gramMesh M):ℂ)*
      Complex.exp ((j:ℂ)*(gramMesh M:ℂ)*
        ((gramGridX M l+(k:ℝ)*gramMesh M/2:ℝ):ℂ)*Complex.I)
  let W : ℤ × ℤ → ℂ := fun p =>
    (literalHeatWeylCharacteristic r ((p.1:ℝ)*gramMesh M)
      ((p.2:ℝ)*gramMesh M):ℂ)*literalPhysicalHeatWeylAtom hM p.1 p.2 l l'
  have hW : Summable W := (actual_periodic_heat_weyl_absolute_entries hM hr0 hr l l').of_norm
  have he (t : ℤ) : ((e t: S):ℤ) = literalHeatCenteredShift M l l' t := rfl
  have hc (k : ℤ) :
      S.indicator (fun k => ∑' j : ℤ, phase k j) k = ∑' j : ℤ, W (j,k) := by
    by_cases H : gramResidue hM ((l.val:ℤ)+k) = l'
    · simp only [Set.indicator_of_mem (show k ∈ S from H),W,literalPhysicalHeatWeylAtom,
        if_pos H,phase]
    · simp only [Set.indicator_of_notMem (show k ∉ S from H),W,literalPhysicalHeatWeylAtom,
        if_neg H,mul_zero,tsum_zero]
  have hJ :
      (∑' t : ℤ, ∑' j : ℤ, phase (literalHeatCenteredShift M l l' t) j) = ∑' p, W p := by
    calc
      _ = (∑' t : ℤ, ∑' j : ℤ, phase ((e t: S):ℤ) j) := by simp only [he]
      _ = (∑' k : S, ∑' j : ℤ, phase (k:ℤ) j) := by
        let φ : S → ℂ := fun k => ∑' j : ℤ, phase (k:ℤ) j
        change (∑' t : ℤ, φ (e t)) = ∑' k : S, φ k
        exact e.tsum_eq φ
      _ = (∑' k : ℤ, S.indicator (fun k => ∑' j : ℤ, phase k j) k) :=
        tsum_subtype S (fun k : ℤ => ∑' j : ℤ, phase k j)
      _ = (∑' k : ℤ, ∑' j : ℤ, W (j,k)) := tsum_congr hc
      _ = (∑' p : ℤ × ℤ, W (p.2,p.1)) := hW.prod_symm.tsum_prod.symm
      _ = _ := (Equiv.prodComm ℤ ℤ).tsum_eq W
  have H := actual_periodic_heat_detector_weyl_row hM hr0 hr l l'
  change _ = (((1/(M:ℝ):ℝ):ℂ))*(∑' p, W p)
  rw [← hJ]
  exact H

#print axioms LLLNormalizedHermiteOrigin.actual_periodic_heat_weyl_absolute_entries
#print axioms LLLNormalizedHermiteOrigin.actual_periodic_heat_detector_weyl_identity

end LLLNormalizedHermiteOrigin


open scoped BigOperators Topology
open Filter

noncomputable section

namespace LLLCoulombAlias

set_option maxHeartbeats 1500000

abbrev Alias := ℤ × ℤ

def aliasSq (L x y : ℝ) (p : Alias) : ℝ :=
  (x + L * (p.1 : ℝ))^2 + (y + L * (p.2 : ℝ))^2

def aliasRadius (L x y : ℝ) (p : Alias) : ℝ :=
  Real.sqrt (aliasSq L x y p)

lemma aliasSq_nonneg (L x y : ℝ) (p : Alias) : 0 ≤ aliasSq L x y p := by
  unfold aliasSq
  positivity

lemma aliasRadius_sq (L x y : ℝ) (p : Alias) :
    aliasRadius L x y p ^ 2 = aliasSq L x y p :=
  Real.sq_sqrt (aliasSq_nonneg L x y p)

lemma centered_coord_lower {L x : ℝ} (hL : 1 ≤ L) (hx : |x| ≤ L/2) (n : ℤ) :
    (n.natAbs : ℝ) / 2 ≤ |x + L * (n : ℝ)| := by
  by_cases hn : n.natAbs = 0
  · simp [hn]
  · have hnat : 1 ≤ n.natAbs := by omega
    have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hnat
    have h0 : 0 ≤ L := by linarith
    have ht := abs_add_le (x + L * (n : ℝ)) (-x)
    have harg : x + L * (n : ℝ) + (-x) = L * (n : ℝ) := by ring
    rw [harg, abs_mul, abs_of_nonneg h0, abs_neg, ← Int.cast_abs,
      ← Int.cast_natAbs] at ht
    have hp : 0 ≤ (L-1)*((n.natAbs : ℝ)-1/2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [ht, hx, hp, h1]

lemma centered_coord_sq_lower {L x : ℝ} (hL : 1 ≤ L) (hx : |x| ≤ L/2) (n : ℤ) :
    (n.natAbs : ℝ) / 4 ≤ (x + L * (n : ℝ))^2 := by
  by_cases hn : n.natAbs = 0
  · simpa [hn] using (sq_nonneg (x + L * (n : ℝ)))
  · have hnat : 1 ≤ n.natAbs := by omega
    have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hnat
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ (n.natAbs : ℝ)/2)
      (abs_nonneg (x + L * (n : ℝ)))).2 (centered_coord_lower hL hx n)
    rw [sq_abs] at hh
    have hprod : 0 ≤ (n.natAbs : ℝ) * ((n.natAbs : ℝ)-1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith only [hh, hprod]

lemma centered_alias_lower {L x y : ℝ} (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) (p : Alias) :
    ((p.1.natAbs : ℝ) + (p.2.natAbs : ℝ)) / 4 ≤ aliasSq L x y p := by
  unfold aliasSq
  linarith only [centered_coord_sq_lower hL hx p.1, centered_coord_sq_lower hL hy p.2]

def geometric (c : ℝ) : ℝ := Real.exp (-c/4)

def lineConstant (c : ℝ) : ℝ := (1+geometric c)/(1-geometric c)

lemma geometric_pos (c : ℝ) : 0 < geometric c := Real.exp_pos _

lemma geometric_lt_one {c : ℝ} (hc : 0 < c) : geometric c < 1 := by
  unfold geometric
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem int_geometric_of_base (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) ∧
      (∑' n : ℤ, r ^ n.natAbs) = (1+r)/(1-r) := by
  have hNat : HasSum (fun n : ℕ => r^n) (1-r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have e0 : (fun n : ℕ => r ^ (n : ℤ).natAbs) = (fun n : ℕ => r^n) := by
    funext n
    rw [Int.natAbs_natCast]
  have e1 : (fun n : ℕ => r ^ (-(n+1 : ℤ)).natAbs) = (fun n : ℕ => r^n*r) := by
    funext n
    change r ^ (Int.negSucc n).natAbs = r^n*r
    change r ^ (n+1) = r^n*r
    exact pow_succ r n
  have hNat' : HasSum (fun n : ℕ => r ^ (n : ℤ).natAbs) (1-r)⁻¹ := by
    rw [e0]
    exact hNat
  have hNeg : HasSum (fun n : ℕ => r ^ (-(n+1 : ℤ)).natAbs) ((1-r)⁻¹*r) := by
    rw [e1]
    exact HasSum.mul_right r hNat
  have hAll : HasSum (fun n : ℤ => r ^ n.natAbs) ((1-r)⁻¹+(1-r)⁻¹*r) :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs) hNat' hNeg
  refine ⟨hAll.summable, hAll.tsum_eq.trans ?_⟩
  rw [div_eq_mul_inv, add_mul, one_mul, mul_comm r ((1-r)⁻¹)]

theorem int_geometric (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => geometric c ^ n.natAbs) ∧
      (∑' n : ℤ, geometric c ^ n.natAbs) = lineConstant c :=
  int_geometric_of_base (geometric c) (geometric_pos c).le (geometric_lt_one hc)

def productGeometric (c : ℝ) (p : Alias) : ℝ :=
  geometric c ^ p.1.natAbs * geometric c ^ p.2.natAbs

lemma product_geometric (c : ℝ) (hc : 0 < c) :
    Summable (productGeometric c) ∧ (∑' p, productGeometric c p) = lineConstant c ^ 2 := by
  have h := int_geometric c hc
  have hh : Summable (productGeometric c) :=
    h.1.mul_of_nonneg h.1 (fun _ => pow_nonneg (geometric_pos c).le _)
      (fun _ => pow_nonneg (geometric_pos c).le _)
  refine ⟨hh, ?_⟩
  change (∑' p : Alias, geometric c ^ p.1.natAbs * geometric c ^ p.2.natAbs) =
    lineConstant c ^ 2
  rw [← h.1.tsum_mul_tsum h.1 hh, h.2, pow_two]

lemma gaussian_dominated {c L x y : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) (p : Alias) :
    Real.exp (-c*aliasSq L x y p) ≤ productGeometric c p := by
  calc
    _ ≤ Real.exp (((p.1.natAbs : ℝ)+(p.2.natAbs : ℝ)) * (-c/4)) := by
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_left (centered_alias_lower hL hx hy p) hc.le
      linarith only [he]
    _ = _ := by
      unfold productGeometric geometric
      rw [add_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]

theorem gaussian_alias_summable {c L x y : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    Summable (fun p => Real.exp (-c*aliasSq L x y p)) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (gaussian_dominated hc hL hx hy) (product_geometric c hc).1

def weightedGaussian (c L x y : ℝ) (p : Alias) : ℝ :=
  aliasRadius L x y p * Real.exp (-c*aliasSq L x y p)

lemma radius_exp_dominated {c L x y : ℝ} (hc : 0 < c) (p : Alias) :
    weightedGaussian c L x y p ≤ (1+2/c) * Real.exp (-(c/2)*aliasSq L x y p) := by
  let Q := aliasSq L x y p
  let R := aliasRadius L x y p
  have hQ : 0 ≤ Q := aliasSq_nonneg L x y p
  have hr : R^2 = Q := aliasRadius_sq L x y p
  have hR : R ≤ 1 + Q := by
    nlinarith only [hr, sq_nonneg (R-1/2)]
  have hcoeff : (2/c)*(c/2) = 1 := by field_simp [hc.ne']
  have hright : Q ≤ (1+2/c)*((c/2)*Q) := by
    calc
      Q = (2/c)*((c/2)*Q) := by rw [← mul_assoc, hcoeff, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlin : 1 + Q ≤ (1+2/c)*(1+(c/2)*Q) := by
    rw [mul_add, mul_one]
    linarith only [hright, div_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le]
  have hp : 0 ≤ 1+2/c := by positivity
  have hex : 1+(c/2)*Q ≤ Real.exp ((c/2)*Q) := by
    simpa [add_comm] using (Real.add_one_le_exp ((c/2)*Q))
  have hh := hR.trans (hlin.trans (mul_le_mul_of_nonneg_left hex hp))
  change R * Real.exp (-c*Q) ≤ _
  calc
    _ ≤ (1+2/c) * Real.exp ((c/2)*Q) * Real.exp (-c*Q) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      change Real.exp ((c/2)*Q + -c*Q) = Real.exp (-(c/2)*Q)
      congr 1 <;> ring

def aliasConstant (c : ℝ) : ℝ := (1+2/c) * lineConstant (c/2)^2

/-- All translations of the square alias grid, no number of retained
aliases or flux-dependent factor. -/
theorem gaussian_weighted_alias_uniform {c L x y : ℝ} (hc : 0 < c) (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    Summable (weightedGaussian c L x y) ∧
      (∑' p, weightedGaussian c L x y p) ≤ aliasConstant c := by
  have hC : 0 ≤ 1+2/c := by positivity
  have h := product_geometric (c/2) (by positivity)
  have hs : Summable (fun p => (1+2/c)*productGeometric (c/2) p) := h.1.mul_left _
  have hp (p : Alias) : weightedGaussian c L x y p ≤
      (1+2/c)*productGeometric (c/2) p :=
    (radius_exp_dominated hc p).trans
      (mul_le_mul_of_nonneg_left (gaussian_dominated (by positivity) hL hx hy p) hC)
  have hh : Summable (weightedGaussian c L x y) :=
    Summable.of_nonneg_of_le (fun p => by
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hp hs
  refine ⟨hh, ?_⟩
  calc
    _ ≤ ∑' p, (1+2/c)*productGeometric (c/2) p := hh.tsum_le_tsum hp hs
    _ = aliasConstant c := by rw [h.1.tsum_mul_left, h.2, aliasConstant]

def coulombWeight (L x y : ℝ) (p : Alias) : ℝ :=
  (2*Real.pi / aliasRadius L x y p) * Real.exp (-aliasSq L x y p / 2)

def oscillatorRate (r : ℝ) : ℝ := (1+r)/(4*(1-r))
def detectorWeight (r L x y : ℝ) (p : Alias) : ℝ :=
  (1/(1-r)) * Real.exp (-(oscillatorRate r)*aliasSq L x y p)

def ratioRate (r : ℝ) : ℝ := r/(1-r)
def ratioScale (r : ℝ) : ℝ := 1/(2*Real.pi*(1-r)^2)
def physicalAliasConstant (r : ℝ) : ℝ := ratioScale r * aliasConstant (ratioRate r)

theorem literal_weight_ratio {r L x y : ℝ} (hr : r < 1) (p : Alias)
    (hp : 0 < aliasRadius L x y p) :
    detectorWeight r L x y p ^ 2 / coulombWeight L x y p =
      ratioScale r * weightedGaussian (ratioRate r) L x y p := by
  let Q := aliasSq L x y p
  let R := aliasRadius L x y p
  have h1 : 0 < 1-r := by linarith
  have ha : 2 * (-(oscillatorRate r)*Q) - (-Q/2) = -(ratioRate r)*Q := by
    unfold oscillatorRate ratioRate
    field_simp [h1.ne']
    <;> ring
  change ((1/(1-r))*Real.exp (-(oscillatorRate r)*Q))^2 /
    ((2*Real.pi/R)*Real.exp (-Q/2)) = ratioScale r * (R * Real.exp (-(ratioRate r)*Q))
  rw [mul_pow, ← Real.exp_nat_mul]
  calc
    _ = (1/(2*Real.pi*(1-r)^2))*R *
        (Real.exp (2 * (-(oscillatorRate r)*Q)) / Real.exp (-Q/2)) := by
        field_simp [h1.ne', hp.ne', Real.pi_ne_zero, (Real.exp_pos (-Q/2)).ne']
        <;> ring
    _ = _ := by rw [← Real.exp_sub, ha]; unfold ratioScale; ring

theorem literal_ratio_alias_bound {r L x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hL : 1 ≤ L) (hx : |x| ≤ L/2) (hy : |y| ≤ L/2)
    (hpos : ∀ p, 0 < aliasRadius L x y p) :
    Summable (fun p => detectorWeight r L x y p ^ 2 / coulombWeight L x y p) ∧
      (∑' p, detectorWeight r L x y p ^ 2 / coulombWeight L x y p) ≤
        physicalAliasConstant r := by
  have hr : 0 < ratioRate r := div_pos hr0 (by linarith)
  have hs : 0 ≤ ratioScale r := by
    unfold ratioScale
    positivity
  have h := gaussian_weighted_alias_uniform hr hL hx hy
  have hh := h.1.mul_left (ratioScale r)
  have he (p : Alias) := literal_weight_ratio hr1 p (hpos p)
  refine ⟨hh.congr (fun p => (he p).symm), ?_⟩
  calc
    _ = (∑' p, ratioScale r * weightedGaussian (ratioRate r) L x y p) := tsum_congr he
    _ = ratioScale r * (∑' p, weightedGaussian (ratioRate r) L x y p) := h.1.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 hs

lemma detector_summable {r L x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hL : 1 ≤ L) (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    Summable (detectorWeight r L x y) := by
  have h1 : 0 < 1-r := by linarith
  have h2 : 0 < 1+r := by linarith
  have hrate : 0 < oscillatorRate r := by unfold oscillatorRate; positivity
  exact (gaussian_alias_summable hrate hL hx hy).mul_left _

lemma weight_pos {L x y : ℝ} (p : Alias) (hp : 0 < aliasRadius L x y p) :
    0 < coulombWeight L x y p := by
  unfold coulombWeight
  positivity


/-- An individual nonscalar alias class has positive distance to the
origin; far aliases need only the integer spacing bound. -/
lemma nonscalar_radius_floor {L x y : ℝ} (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2)
    (hpos : ∀ p, 0 < aliasRadius L x y p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Alias, δ ≤ aliasRadius L x y p := by
  let δ := min (aliasRadius L x y ((0 : ℤ), (0 : ℤ))) (1/2)
  refine ⟨δ, lt_min (hpos _) (by norm_num), ?_⟩
  intro p
  have hR : 0 ≤ aliasRadius L x y p := (hpos p).le
  have hxR : |x + L * (p.1 : ℝ)| ≤ aliasRadius L x y p := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).1
    rw [sq_abs, aliasRadius_sq]
    unfold aliasSq
    linarith only [sq_nonneg (y + L * (p.2 : ℝ))]
  have hyR : |y + L * (p.2 : ℝ)| ≤ aliasRadius L x y p := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).1
    rw [sq_abs, aliasRadius_sq]
    unfold aliasSq
    linarith only [sq_nonneg (x + L * (p.1 : ℝ))]
  by_cases h1 : p.1 = 0
  · by_cases h2 : p.2 = 0
    · have hp : p = ((0 : ℤ), (0 : ℤ)) := Prod.ext h1 h2
      rw [hp]
      exact min_le_left _ _
    · have hNat : 1 ≤ p.2.natAbs := by
        have hn : p.2.natAbs ≠ 0 := fun h => h2 (Int.natAbs_eq_zero.mp h)
        omega
      have hReal : (1:ℝ) ≤ (p.2.natAbs:ℝ) := by exact_mod_cast hNat
      have hh := (centered_coord_lower hL hy p.2).trans hyR
      exact (min_le_right _ _).trans (by linarith only [hh,hReal])
  · have hNat : 1 ≤ p.1.natAbs := by
      have hn : p.1.natAbs ≠ 0 := fun h => h1 (Int.natAbs_eq_zero.mp h)
      omega
    have hReal : (1:ℝ) ≤ (p.1.natAbs:ℝ) := by exact_mod_cast hNat
    have hh := (centered_coord_lower hL hx p.1).trans hxR
    exact (min_le_right _ _).trans (by linarith only [hh,hReal])

lemma coulomb_alias_summable {L x y : ℝ} (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2)
    (hpos : ∀ p, 0 < aliasRadius L x y p) :
    Summable (coulombWeight L x y) := by
  obtain ⟨δ,hδ,hd⟩ := nonscalar_radius_floor hL hx hy hpos
  have h0 := gaussian_alias_summable (by norm_num : (0:ℝ) < 1/2) hL hx hy
  have hS := h0.mul_left (2*Real.pi/δ)
  apply Summable.of_nonneg_of_le (fun p => (weight_pos p (hpos p)).le) _ hS
  intro p
  have hh : 2*Real.pi / aliasRadius L x y p ≤ 2*Real.pi/δ :=
    div_le_div_of_nonneg_left (by positivity) hδ (hd p)
  have he : -(1/2:ℝ)*aliasSq L x y p = -aliasSq L x y p/2 := by ring
  rw [coulombWeight, he]
  exact mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

private theorem finite_weighted_cs {ι : Type*} (S : Finset ι) (d w : ι → ℝ)
    (hw : ∀ p ∈ S, 0 < w p) :
    (∑ p ∈ S, d p)^2 ≤ (∑ p ∈ S, w p)*(∑ p ∈ S, (d p)^2 / w p) := by
  by_cases e : S.Nonempty
  · have hp := Finset.sum_pos hw e
    have h := Finset.sq_sum_div_le_sum_sq_div S d hw
    exact ((div_le_iff₀ hp).1 h).trans_eq (mul_comm _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp e]
    simp

theorem infinite_weighted_cs {ι : Type*} (d w : ι → ℝ) (hw : ∀ p, 0 < w p)
    (hd : Summable d) (hs : Summable w) (hquot : Summable (fun p => (d p)^2 / w p)) :
    (∑' p, d p)^2 ≤ (∑' p, w p)*(∑' p, (d p)^2 / w p) := by
  have t1 : Tendsto (fun S : Finset ι => ∑ p ∈ S, d p) atTop (𝓝 (∑' p, d p)) := hd.hasSum
  have t2 : Tendsto (fun S : Finset ι => ∑ p ∈ S, w p) atTop (𝓝 (∑' p, w p)) := hs.hasSum
  have t3 : Tendsto (fun S : Finset ι => ∑ p ∈ S, (d p)^2 / w p) atTop
    (𝓝 (∑' p, (d p)^2 / w p)) := hquot.hasSum
  exact le_of_tendsto_of_tendsto' (t1.pow 2) (t2.mul t3)
    (fun S => finite_weighted_cs S d w (fun p _ => hw p))

def folded (r L x y M : ℝ) (phase : Alias → ℂ) : ℂ :=
  ((1/M : ℝ) : ℂ) * ∑' p, (detectorWeight r L x y p : ℂ)*phase p

/-- The folded coefficient inequality for the literal physical Coulomb
weights and the Gaussian detector, allowing all true alias phases. -/
theorem physical_folded_comparison {r L x y M : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hM : 0 < M)
    (hL : 1 ≤ L) (hx : |x| ≤ L/2) (hy : |y| ≤ L/2)
    (hpos : ∀ p, 0 < aliasRadius L x y p)
    (phase : Alias → ℂ) (hphase : ∀ p, ‖phase p‖ = 1) :
    ‖folded r L x y M phase‖^2 ≤
      (physicalAliasConstant r / M^2) * (∑' p, coulombWeight L x y p) := by
  let d := detectorWeight r L x y
  let w := coulombWeight L x y
  have hd : Summable d := detector_summable hr0 hr1 hL hx hy
  have hd0 (p : Alias) : 0 ≤ d p := by
    change 0 ≤ detectorWeight r L x y p
    have h1 : 0 < 1-r := by linarith
    unfold detectorWeight
    positivity
  have hnorm (p : Alias) : ‖(d p : ℂ)*phase p‖ = d p := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 p), hphase, mul_one]
  have hc : Summable (fun p => ‖(d p : ℂ)*phase p‖) := hd.congr (fun p => (hnorm p).symm)
  have hz : ‖∑' p, (d p : ℂ)*phase p‖ ≤ ∑' p, d p := by
    calc
      _ ≤ ∑' p, ‖(d p : ℂ)*phase p‖ := norm_tsum_le_tsum_norm hc
      _ = _ := tsum_congr hnorm
  have hratio := literal_ratio_alias_bound hr0 hr1 hL hx hy hpos
  have hw_pos (p : Alias) : 0 < w p := weight_pos p (hpos p)
  have hCS := infinite_weighted_cs d w hw_pos hd (coulomb_alias_summable hL hx hy hpos) hratio.1
  have hq := (sq_le_sq₀ (norm_nonneg _) (tsum_nonneg hd0)).2 hz
  have hf := hq.trans (hCS.trans (mul_le_mul_of_nonneg_left hratio.2
    (tsum_nonneg (fun p => (hw_pos p).le))))
  have hscale : 0 ≤ 1/M^2 := by positivity
  have hh := mul_le_mul_of_nonneg_left hf hscale
  change ‖((1/M : ℝ) : ℂ) * ∑' p, (d p : ℂ)*phase p‖^2 ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM), mul_pow]
  have hscalar : (1/M)^2 = (1/M^2) := by rw [div_pow, one_pow]
  rw [hscalar]
  calc
    _ ≤ (1/M^2)*((∑' p, w p) * physicalAliasConstant r) := hh
    _ = _ := by ring


theorem nonscalar_centered_positive {L x y : ℝ} (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) (hnonscalar : x ≠ 0 ∨ y ≠ 0)
    (p : Alias) : 0 < aliasRadius L x y p := by
  have hQ := aliasSq_nonneg L x y p
  apply Real.sqrt_pos.2
  by_contra hbad
  have hz : aliasSq L x y p = 0 := le_antisymm (le_of_not_gt hbad) hQ
  have hi := centered_alias_lower hL hx hy p
  rw [hz] at hi
  have hp : (p.1.natAbs : ℝ) = 0 := by
    have h : 0 ≤ (p.1.natAbs : ℝ) := by positivity
    have h' : 0 ≤ (p.2.natAbs : ℝ) := by positivity
    linarith only [hi,h,h']
  have hq : (p.2.natAbs : ℝ) = 0 := by
    have h : 0 ≤ (p.2.natAbs : ℝ) := by positivity
    linarith only [hi,h,hp]
  have hp1 : p.1 = 0 := Int.natAbs_eq_zero.mp (by exact_mod_cast hp)
  have hp2 : p.2 = 0 := Int.natAbs_eq_zero.mp (by exact_mod_cast hq)
  have he : x^2+y^2=0 := by simpa [aliasSq, hp1, hp2] using hz
  rcases hnonscalar with hx' | hy'
  · have hp : 0 < x^2 := (pow_pos (abs_pos.mpr hx') 2).trans_eq (sq_abs x)
    nlinarith only [he, hp, sq_nonneg y]
  · have hp : 0 < y^2 := (pow_pos (abs_pos.mpr hy') 2).trans_eq (sq_abs y)
    nlinarith only [he, hp, sq_nonneg x]

def exactCoulombForm {α : Type*} [Fintype α]
    (A L : ℝ) (x y witness : α → ℝ) : ℝ :=
  (1/(2*A)) * ∑ a, (∑' p, coulombWeight L (x a) (y a) p) * witness a

/-- Count-uniform comparison used at filling one. The class labels are
only nonscalar classes. The witness is the squared projected density
mode, so the only requirement on it is nonnegativity. -/
theorem coulomb_comparison {α : Type*} [Fintype α]
    {r L M A : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hM : 0 < M) (hA : 0 < A)
    (hL : 1 ≤ L) (x y witness : α → ℝ)
    (hx : ∀ a, |x a| ≤ L/2) (hy : ∀ a, |y a| ≤ L/2)
    (hn : ∀ a, x a ≠ 0 ∨ y a ≠ 0) (hw : ∀ a, 0 ≤ witness a)
    (phase : α → Alias → ℂ) (hφ : ∀ a p, ‖phase a p‖ = 1) :
    (∑ a, ‖folded r L (x a) (y a) M (phase a)‖ ^ 2 * witness a) ≤
      (2*A/M^2 * physicalAliasConstant r) * exactCoulombForm A L x y witness := by
  calc
    _ ≤ ∑ a, (physicalAliasConstant r/M^2) *
        ((∑' p, coulombWeight L (x a) (y a) p) * witness a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (physical_folded_comparison hr0 hr1 hM hL
        (hx a) (hy a) (nonscalar_centered_positive hL (hx a) (hy a) (hn a))
        (phase a) (hφ a)) (hw a)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold exactCoulombForm
      field_simp [hM.ne', hA.ne']
      <;> ring

#print axioms LLLCoulombAlias.coulomb_comparison

#print axioms LLLCoulombAlias.gaussian_weighted_alias_uniform
#print axioms LLLCoulombAlias.literal_ratio_alias_bound
#print axioms LLLCoulombAlias.physical_folded_comparison

end LLLCoulombAlias

/-! Bind the already audited Coulomb estimate to the newly literal magnetic
    Weyl series. The old translated-grid estimates are not reproved here. -/
namespace LLLNormalizedHermiteOrigin

private def heatCoulombAliasMomentum {M : ℕ} (l : Fin M) (m : ℤ) : ℝ :=
  heatImageCoordinate M l m

def literalHeatAliasCharacteristic {M : ℕ} (r : ℝ) (l l' : Fin M)
    (p : ℤ × ℤ) : ℝ :=
  LLLCoulombAlias.detectorWeight r (gramSide M) (gramGridX M l) (gramGridX M l') p

def literalHeatAliasCoulombWeight {M : ℕ} (l l' : Fin M) (p : ℤ × ℤ) : ℝ :=
  LLLCoulombAlias.coulombWeight (gramSide M) (gramGridX M l) (gramGridX M l') p

private theorem heat_alias_lift {M : ℕ} (hM : 0 < M) (l : Fin M) (m : ℤ) :
    heatCoulombAliasMomentum l m = gramMesh M*(gramLinePoint M l m:ℝ) := by
  unfold heatCoulombAliasMomentum heatImageCoordinate gramGridX gramLinePoint
  push_cast
  rw [← gramMesh_times_flux hM] <;> ring

/-- The archived detector alias is the physical angular Weyl characteristic,
    without rescaling the reciprocal mesh or changing midpoint phases. -/
theorem actual_heat_coulomb_alias_characteristic_match {M : ℕ}
    (r : ℝ) (l l' : Fin M) (p : ℤ × ℤ) :
    literalHeatAliasCharacteristic r l l' p =
      literalHeatWeylCharacteristic r (heatCoulombAliasMomentum l p.1)
        (heatCoulombAliasMomentum l' p.2) := by
  have e (l : Fin M) (n : ℤ) :
      gramGridX M l+gramSide M*(n:ℝ) = heatCoulombAliasMomentum l n := by
    unfold heatCoulombAliasMomentum heatImageCoordinate
    rw [mul_comm (gramSide M)]
  unfold literalHeatAliasCharacteristic LLLCoulombAlias.detectorWeight
    LLLCoulombAlias.aliasSq literalHeatWeylCharacteristic
    LLLCoulombAlias.oscillatorRate heatBeta
  rw [e l p.1,e l' p.2]
  ring

private theorem heat_coulomb_side_ge_one {M : ℕ} (hM : 0 < M) : 1 ≤ gramSide M := by
  have hM1 : 1 ≤ M := hM
  have h1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM1
  have h2 : (2*Real.pi)*1 ≤ (2*Real.pi)*(M:ℝ) :=
    mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
  have h3 : (1:ℝ) ≤ (2*Real.pi)*1 := by nlinarith only [Real.two_le_pi]
  change 1 ≤ Real.sqrt (2*Real.pi*(M:ℝ))
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (h3.trans h2)

private lemma heat_center_coordinate_nonzero {M : ℕ} (hM : 0 < M) (l : Fin M)
    (hl : l.val ≠ 0) : gramGridX M l ≠ 0 := by
  intro he
  have hmesh := (gramMesh_pos hM).ne'
  have hc : (gramCenteredIndex M l:ℝ) = 0 := by
    change gramMesh M*(gramCenteredIndex M l:ℝ) = 0 at he
    exact (mul_eq_zero.mp he).resolve_left hmesh
  have hz : gramLinePoint M l 0 = 0 := by
    have h : gramCenteredIndex M l = 0 := by exact_mod_cast hc
    simpa only [gramLinePoint,mul_zero,add_zero] using h
  have HH := (gramLinePoint_ediv_emod hM l (0:ℤ)).2
  rw [hz,Int.zero_emod] at HH
  exact hl (by exact_mod_cast HH.symm)

abbrev ActualTorusNonscalarClass (M : ℕ) :=
  {c : Fin M × Fin M // c.1.val ≠ 0 ∨ c.2.val ≠ 0}

end LLLNormalizedHermiteOrigin

namespace LLLNormalizedHermiteOrigin

private lemma heat_alias_shift_residue {M : ℕ} (hM : 0 < M) (p n : ℤ) :
    gramResidue hM (p+(M:ℤ)*n) = gramResidue hM p := by
  apply Fin.ext
  have H : ((gramResidue hM (p+(M:ℤ)*n)).val:ℤ) = ((gramResidue hM p).val:ℤ) := by
    rw [gramResidue_cast,gramResidue_cast,Int.add_mul_emod_self_left]
  exact_mod_cast H

private lemma heat_alias_mesh_square {M : ℕ} (hM : 0 < M) :
    (M:ℝ)*gramMesh M^2 = 2*Real.pi := by
  calc
    _ = gramMesh M*(gramMesh M*(M:ℝ)) := by ring
    _ = _ := by rw [gramMesh_times_flux hM]; exact heat_mesh_times_side hM

def literalHeatAliasLiftPhase (M : ℕ) (j k m n : ℤ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*((m*k+n*j+(M:ℤ)*m*n:ℤ):ℂ)*Complex.I)

private lemma heat_alias_lift_phase_norm (M : ℕ) (j k m n : ℤ) :
    ‖literalHeatAliasLiftPhase M j k m n‖ = 1 := by
  have harg : ((Real.pi:ℂ)*((m*k+n*j+(M:ℤ)*m*n:ℤ):ℂ)) =
      ((Real.pi*((m*k+n*j+(M:ℤ)*m*n:ℤ):ℝ):ℝ):ℂ) := by
    push_cast <;> rfl
  unfold literalHeatAliasLiftPhase
  rw [harg,Complex.norm_exp,Complex.mul_re]
  simp

/-- Exact magnetic Weyl phase for the physical integer image, not merely
    its norm. It is exp(i π (m k + n j + M m n)). -/
theorem actual_heat_weyl_alias_phase {M : ℕ} (hM : 0 < M) (j k m n : ℤ)
    (l l' : Fin M) :
    literalPhysicalHeatWeylAtom hM (j+(M:ℤ)*m) (k+(M:ℤ)*n) l l' =
      literalHeatAliasLiftPhase M j k m n*literalPhysicalHeatWeylAtom hM j k l l' := by
  have hrow : gramResidue hM ((l.val:ℤ)+(k+(M:ℤ)*n)) =
      gramResidue hM ((l.val:ℤ)+k) := by
    rw [← add_assoc,heat_alias_shift_residue hM]
  let a := gramMesh M
  let E : ℂ := (j:ℂ)*(a:ℂ)*((gramGridX M l+(k:ℝ)*a/2:ℝ):ℂ)*Complex.I
  let R : ℂ := ((m*gramCenteredIndex M l:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)
  let P : ℂ := (Real.pi:ℂ)*((m*k+n*j+(M:ℤ)*m*n:ℤ):ℂ)*Complex.I
  have harea : (M:ℂ)*(a:ℂ)^2 = 2*(Real.pi:ℂ) := by
    exact_mod_cast heat_alias_mesh_square hM
  have hphase :
      ((j+(M:ℤ)*m:ℤ):ℂ)*(a:ℂ)*
        ((gramGridX M l+((k+(M:ℤ)*n:ℤ):ℝ)*a/2:ℝ):ℂ)*Complex.I =
        (E+R)+P := by
    dsimp only [E,R,P]
    unfold gramGridX
    push_cast
    linear_combination ((m:ℂ)*(gramCenteredIndex M l:ℂ)+
        ((m:ℂ)*(k:ℂ)+(n:ℂ)*(j:ℂ)+(M:ℂ)*(m:ℂ)*(n:ℂ))/2)*Complex.I*harea
  unfold literalPhysicalHeatWeylAtom literalHeatAliasLiftPhase
  rw [hrow]
  by_cases hk : gramResidue hM ((l.val:ℤ)+k) = l'
  · simp only [if_pos hk]
    change Complex.exp (((j+(M:ℤ)*m:ℤ):ℂ)*(a:ℂ)*
      ((gramGridX M l+((k+(M:ℤ)*n:ℤ):ℝ)*a/2:ℝ):ℂ)*Complex.I) =
        Complex.exp P*Complex.exp E
    rw [hphase,Complex.exp_add,Complex.exp_add]
    have hR : Complex.exp R = 1 := Complex.exp_int_mul_two_pi_mul_I
      (m*gramCenteredIndex M l)
    rw [hR,mul_one,mul_comm]
  · simp only [if_neg hk,mul_zero]


def literalFoldedHeatCoefficient {M : ℕ} (r : ℝ) (l l' : Fin M) : ℂ :=
  LLLCoulombAlias.folded r (gramSide M) (gramGridX M l) (gramGridX M l') (M:ℝ)
    (fun p => literalHeatAliasLiftPhase M (gramCenteredIndex M l) (gramCenteredIndex M l') p.1 p.2)

private theorem heat_alias_center_nonzero {M : ℕ} (hM : 0 < M) (c : ActualTorusNonscalarClass M) :
    gramGridX M c.val.1 ≠ 0 ∨ gramGridX M c.val.2 ≠ 0 := by
  rcases c.property with h | h
  · exact Or.inl (heat_center_coordinate_nonzero hM c.val.1 h)
  · exact Or.inr (heat_center_coordinate_nonzero hM c.val.2 h)

/-- The actual phase-retaining coefficient of a nonscalar magnetic class
    obeys the already audited uniform weighted comparison. -/
theorem actual_folded_heat_coefficient_coulomb_comparison {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/2) (c : ActualTorusNonscalarClass M) :
    ‖literalFoldedHeatCoefficient r c.val.1 c.val.2‖^2 ≤
      (LLLCoulombAlias.physicalAliasConstant r / (M:ℝ)^2)*
        (∑' p : ℤ × ℤ, literalHeatAliasCoulombWeight c.val.1 c.val.2 p) := by
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hL := heat_coulomb_side_ge_one hM
  have hx := high_centered_abs hM c.val.1
  have hy := high_centered_abs hM c.val.2
  have hn := heat_alias_center_nonzero hM c
  exact LLLCoulombAlias.physical_folded_comparison hr0 (by linarith only [hr]) hMR
    hL hx hy (LLLCoulombAlias.nonscalar_centered_positive hL hx hy hn) _
    (fun p => heat_alias_lift_phase_norm M (gramCenteredIndex M c.val.1)
      (gramCenteredIndex M c.val.2) p.1 p.2)

def literalNonscalarHeatClasses (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun c => c.1.val ≠ 0 ∨ c.2.val ≠ 0

def literalNonscalarHeatCoulombForm (M : ℕ) (witness : Fin M × Fin M → ℝ) : ℝ :=
  (1/(2*(gramSide M)^2)) * ∑ c ∈ literalNonscalarHeatClasses M,
    (∑' p : ℤ × ℤ, literalHeatAliasCoulombWeight c.1 c.2 p) * witness c

private theorem heat_coulomb_rescale (L M C S : ℝ) (hL : L ≠ 0) (hM : M ≠ 0) :
    (C/M^2)*S = (2*L^2/M^2*C)*((1/(2*L^2))*S) := by
  field_simp [hL,hM]
  <;> ring

/-- Actual orbital Weyl weights compare to the original physical Coulomb
    form for all witnesses nonnegative on the literal nonscalar classes.
    The finite filter is precisely the class set used for the Coulomb form. -/
theorem actual_torus_heat_weyl_to_coulomb_comparison {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1/2)
    (witness : Fin M × Fin M → ℝ)
    (hw : ∀ c ∈ literalNonscalarHeatClasses M, 0 ≤ witness c) :
    (∑ c ∈ literalNonscalarHeatClasses M,
      ‖literalFoldedHeatCoefficient r c.1 c.2‖^2*witness c) ≤
        (2*(gramSide M)^2/(M:ℝ)^2 * LLLCoulombAlias.physicalAliasConstant r) *
          literalNonscalarHeatCoulombForm M witness := by
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hL : gramSide M ≠ 0 := (gramSide_pos hM).ne'
  let S : Fin M × Fin M → ℝ := fun c =>
    (∑' p : ℤ × ℤ, literalHeatAliasCoulombWeight c.1 c.2 p) * witness c
  let C : ℝ := LLLCoulombAlias.physicalAliasConstant r
  calc
    _ ≤ ∑ c ∈ literalNonscalarHeatClasses M, (C/(M:ℝ)^2) * S c := by
      apply Finset.sum_le_sum
      intro c hc
      have hd : c.1.val ≠ 0 ∨ c.2.val ≠ 0 := (Finset.mem_filter.mp hc).2
      let d : ActualTorusNonscalarClass M := ⟨c, hd⟩
      have hcoeff : ‖literalFoldedHeatCoefficient r c.1 c.2‖^2 ≤
          (C/(M:ℝ)^2)*(∑' p : ℤ × ℤ, literalHeatAliasCoulombWeight c.1 c.2 p) :=
        actual_folded_heat_coefficient_coulomb_comparison hM hr0 hr d
      calc
        _ ≤ ((C/(M:ℝ)^2)*(∑' p : ℤ × ℤ, literalHeatAliasCoulombWeight c.1 c.2 p)) * witness c :=
          mul_le_mul_of_nonneg_right hcoeff (hw c hc)
        _ = _ := mul_assoc _ _ _
    _ = (C/(M:ℝ)^2) * ∑ c ∈ literalNonscalarHeatClasses M, S c := by rw [Finset.mul_sum]
    _ = _ :=
      heat_coulomb_rescale (gramSide M) (M:ℝ) C (∑ c ∈ literalNonscalarHeatClasses M, S c) hL hMR

end LLLNormalizedHermiteOrigin

/-! Fold the actual matrix expansion using the explicit centered
    residue-by-image equivalence and exact magnetic phase. -/
namespace LLLNormalizedHermiteOrigin

private def heatOrbitAliasIndexEquiv {M : ℕ} (hM : 0 < M) :
    ((Fin M × Fin M) × (ℤ × ℤ)) ≃ (ℤ × ℤ) := by
  let e := gramLineEquiv hM
  refine {
    toFun := fun p => (e (p.1.1,p.2.1),e (p.1.2,p.2.2))
    invFun := fun q => (((e.symm q.1).1,(e.symm q.2).1),((e.symm q.1).2,(e.symm q.2).2))
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨j,k⟩,⟨m,n⟩⟩
    change (((e.symm (e (j,m))).1,(e.symm (e (k,n))).1),
      ((e.symm (e (j,m))).2,(e.symm (e (k,n))).2)) = ((j,k),(m,n))
    simp only [e.symm_apply_apply]
  · rintro ⟨j,k⟩
    change (e ((e.symm j).1,(e.symm j).2), e ((e.symm k).1,(e.symm k).2)) = (j,k)
    rw [show ((e.symm j).1,(e.symm j).2) = e.symm j by rfl,
      show ((e.symm k).1,(e.symm k).2) = e.symm k by rfl,
      e.apply_symm_apply,e.apply_symm_apply]

/-- Absolute summability permits first folding through the equivalence,
    then taking the finite sum over physical classes. -/
private theorem heat_tsum_fold_by_class {A B Q : Type*} [Fintype A]
    (e : A × B ≃ Q) (K : Q → ℂ) (H : A → B → ℂ) (T : A → ℂ) (s : ℂ)
    (hK : Summable K) (hterm : ∀ c p, K (e (c,p)) = H c p * T c) :
    s * (∑' q, K q) = ∑ c, (s * (∑' p, H c p)) * T c := by
  let E : A × B → ℂ := fun p => K (e p)
  have hE : Summable E := e.summable_iff.mpr hK
  have hEx : (∑' q, K q) = ∑' q, E q := (e.tsum_eq K).symm
  have hEp : (∑' q, E q) = ∑' c : A, ∑' p : B, E (c,p) := hE.tsum_prod
  calc
    _ = s * (∑' c : A, ∑' p : B, E (c,p)) :=
      congrArg (fun x : ℂ => s*x) (hEx.trans hEp)
    _ = s * (∑ c : A, (∑' p : B, H c p) * T c) := by
      rw [tsum_fintype]
      simp_rw [show ∀ c p, E (c,p) = H c p * T c from hterm, tsum_mul_right]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      exact (mul_assoc _ _ _).symm

private def heatWeylOrbitSummand {M : ℕ} (hM : 0 < M) (r : ℝ) (x y : Fin M)
    (p : ℤ × ℤ) : ℂ :=
  (literalHeatWeylCharacteristic r ((p.1:ℝ)*gramMesh M) ((p.2:ℝ)*gramMesh M):ℂ) *
    literalPhysicalHeatWeylAtom hM p.1 p.2 x y

private def heatWeylClassAtom {M : ℕ} (hM : 0 < M) (x y : Fin M)
    (c : Fin M × Fin M) : ℂ :=
  literalPhysicalHeatWeylAtom hM (gramCenteredIndex M c.1) (gramCenteredIndex M c.2) x y

private def heatWeylClassAlias {M : ℕ} (r : ℝ) (c : Fin M × Fin M)
    (p : ℤ × ℤ) : ℂ :=
  (literalHeatAliasCharacteristic r c.1 c.2 p:ℂ) *
    literalHeatAliasLiftPhase M (gramCenteredIndex M c.1) (gramCenteredIndex M c.2) p.1 p.2

private theorem heatWeylOrbit_reindex {M : ℕ} (hM : 0 < M) (r : ℝ) (x y : Fin M)
    (c : Fin M × Fin M) (p : ℤ × ℤ) :
    heatWeylOrbitSummand hM r x y (heatOrbitAliasIndexEquiv hM (c,p)) =
      heatWeylClassAlias r c p * heatWeylClassAtom hM x y c := by
  change (literalHeatWeylCharacteristic r
    ((gramLinePoint M c.1 p.1:ℝ)*gramMesh M)
    ((gramLinePoint M c.2 p.2:ℝ)*gramMesh M):ℂ) *
    literalPhysicalHeatWeylAtom hM (gramLinePoint M c.1 p.1) (gramLinePoint M c.2 p.2) x y = _
  have h1 : ((gramLinePoint M c.1 p.1:ℝ)*gramMesh M) = heatCoulombAliasMomentum c.1 p.1 :=
    (mul_comm _ _).trans (heat_alias_lift hM c.1 p.1).symm
  have h2 : ((gramLinePoint M c.2 p.2:ℝ)*gramMesh M) = heatCoulombAliasMomentum c.2 p.2 :=
    (mul_comm _ _).trans (heat_alias_lift hM c.2 p.2).symm
  rw [h1,h2,← actual_heat_coulomb_alias_characteristic_match r c.1 c.2 p]
  change (literalHeatAliasCharacteristic r c.1 c.2 p:ℂ) *
    literalPhysicalHeatWeylAtom hM (gramCenteredIndex M c.1+(M:ℤ)*p.1)
      (gramCenteredIndex M c.2+(M:ℤ)*p.2) x y = _
  rw [actual_heat_weyl_alias_phase hM]
  simp only [heatWeylClassAlias,heatWeylClassAtom,mul_assoc]

/-- Actual finite magnetic-class expansion of the literal torus heat
    detector at every row and column. All phases come from the true
    full Weyl atoms and enter the same physical Coulomb bound. -/
theorem actual_torus_heat_detector_folded_orbit_identity {M : ℕ} (hM : 0 < M)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (x y : Fin M) :
    (literalPhysicalOmittedDetector M 0 r x y:ℂ) =
      ∑ c : Fin M × Fin M, literalFoldedHeatCoefficient r c.1 c.2 *
        literalPhysicalHeatWeylAtom hM (gramCenteredIndex M c.1)
          (gramCenteredIndex M c.2) x y := by
  let s : ℂ := ((1/(M:ℝ):ℝ):ℂ)
  have hK : Summable (heatWeylOrbitSummand hM r x y) := by
    unfold heatWeylOrbitSummand
    exact (actual_periodic_heat_weyl_absolute_entries hM hr0 hr x y).of_norm
  calc
    _ = s * (∑' p : ℤ × ℤ, heatWeylOrbitSummand hM r x y p) := by
      exact actual_periodic_heat_detector_weyl_identity hM hr0 hr x y
    _ = ∑ c : Fin M × Fin M, (s * (∑' p : ℤ × ℤ, heatWeylClassAlias r c p)) *
        heatWeylClassAtom hM x y c :=
      heat_tsum_fold_by_class (A := Fin M × Fin M) (B := ℤ × ℤ) (Q := ℤ × ℤ)
        (heatOrbitAliasIndexEquiv hM) (heatWeylOrbitSummand hM r x y)
        (heatWeylClassAlias r) (heatWeylClassAtom hM x y) s hK
        (heatWeylOrbit_reindex hM r x y)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rfl

#print axioms LLLNormalizedHermiteOrigin.actual_heat_coulomb_alias_characteristic_match
#print axioms LLLNormalizedHermiteOrigin.actual_torus_heat_weyl_to_coulomb_comparison
#print axioms LLLNormalizedHermiteOrigin.actual_heat_weyl_alias_phase
#print axioms LLLNormalizedHermiteOrigin.actual_folded_heat_coefficient_coulomb_comparison
#print axioms LLLNormalizedHermiteOrigin.actual_torus_heat_detector_folded_orbit_identity

end LLLNormalizedHermiteOrigin
