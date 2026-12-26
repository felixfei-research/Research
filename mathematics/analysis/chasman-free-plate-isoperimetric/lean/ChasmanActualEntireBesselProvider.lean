import ChasmanActualBallComparison
import Mathlib.Analysis.Calculus.SmoothSeries

namespace ChasmanFreePlate
noncomputable section
open Set Filter
open scoped Topology BigOperators
set_option maxHeartbeats 2500000

/-- Exact homogeneity in the Bessel argument; no analytic convergence
premise is used. -/
theorem actual_bessel_term_scaling (β z a:ℝ) (n:ℕ):
    actualBesselTerm β (a*z) n=a^n*actualBesselTerm β z n:=by
  induction n with
  | zero=>simp [actualBesselTerm]
  | succ n ih=>
    rw [actualBesselTerm,ih,actualBesselTerm,pow_succ]
    ring

theorem actual_bessel_term_abs {β:ℝ} (hβ:0≤β) (z:ℝ) (n:ℕ):
    |actualBesselTerm β z n|=actualBesselTerm β |z| n:=by
  induction n with
  | zero=>simp [actualBesselTerm]
  | succ n ih=>
    rw [actualBesselTerm,abs_div,abs_mul,ih,actualBesselTerm]
    rw [abs_of_nonneg (by positivity : 0≤4*((n:ℝ)+1)*((n:ℝ)+β+1))]

theorem actual_bessel_term_nonneg {β z:ℝ} (hβ:0≤β) (hz:0≤z) (n:ℕ):
    0≤actualBesselTerm β z n:=by
  induction n with
  | zero=>simp [actualBesselTerm]
  | succ n ih=>rw [actualBesselTerm]; positivity

/-- A simple factorial envelope gives the actual entire convergence,
including positive modified arguments as large as desired. -/
theorem actual_bessel_term_factorial_bound {β z:ℝ} (hβ:0≤β) (hz:0≤z) (n:ℕ):
    actualBesselTerm β z n≤(z/4)^n/(n.factorial:ℝ):=by
  induction n with
  | zero=>simp [actualBesselTerm]
  | succ n ih=>
    have hN:0<(n:ℝ)+1:=by positivity
    have hD:0<4*((n:ℝ)+1)*((n:ℝ)+β+1):=by positivity
    have hsmall:0<4*((n:ℝ)+1):=by positivity
    have hbig:4*((n:ℝ)+1)≤4*((n:ℝ)+1)*((n:ℝ)+β+1):=by
      exact le_mul_of_one_le_right hsmall.le (by linarith [hβ,show 0≤(n:ℝ) by positivity])
    rw [actualBesselTerm]
    calc
      _≤((z/4)^n/(n.factorial:ℝ))*z/(4*((n:ℝ)+1)*((n:ℝ)+β+1)):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih hz) hD.le
      _≤((z/4)^n/(n.factorial:ℝ))*z/(4*((n:ℝ)+1)):=
        div_le_div_of_nonneg_left (by positivity) hsmall hbig
      _=(z/4)^(n+1)/((n+1).factorial:ℝ):=by
        rw [Nat.factorial_succ, Nat.cast_mul,pow_succ]
        push_cast
        field_simp [(by positivity : (0:ℝ)<n.factorial).ne',hN.ne']
        <;> ring

theorem actual_bessel_term_entire_summable {β:ℝ} (hβ:0≤β) (z:ℝ):
    Summable (actualBesselTerm β z):=by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial (|z| / 4))
  intro n
  rw [Real.norm_eq_abs,actual_bessel_term_abs hβ]
  exact actual_bessel_term_factorial_bound hβ (abs_nonneg z) n

private lemma odd_linear_le_pow_three (n:ℕ):(2*(n:ℝ)+1)≤3^n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [pow_succ]
    push_cast
    have hn:0≤(n:ℝ):=by positivity
    linarith

private lemma odd_square_le_pow_nine (n:ℕ):(2*(n:ℝ)+1)^2≤9^n:=by
  have H:=pow_le_pow_left₀ (show 0≤2*(n:ℝ)+1 by positivity) (odd_linear_le_pow_three n) 2
  calc
    _≤(3^n:ℝ)^2:=H
    _=9^n:=by rw [←pow_mul,mul_comm n 2,pow_mul];norm_num

/-- Uniform summable envelope on arbitrary compact radius intervals.
The coefficient's polynomial derivative weights are absorbed by
scaling the actual Bessel argument. -/
theorem actual_bessel_weighted_bound {β z C R r:ℝ} (hβ:0≤β) (hR:1≤R) (hr:|r|≤R) (n:ℕ)
    {k:ℝ} (hk:|k|≤(2*(n:ℝ)+1)^2) {p:ℕ} (hp:p≤2*n+1):
    ‖C*actualBesselTerm β z n*k*r^p‖≤
      |C| * R*actualBesselTerm β ((9*R^2)*|z|) n:=by
  have hR0:0≤R:=by linarith
  have hpw:|r|^p≤R^(2*n+1):=
    (pow_le_pow_left₀ (abs_nonneg _) hr _).trans (pow_le_pow_right₀ hR hp)
  have hkn:|k|≤(9:ℝ)^n:=hk.trans (odd_square_le_pow_nine n)
  have hb:0≤actualBesselTerm β |z| n:=actual_bessel_term_nonneg hβ (abs_nonneg _) _
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,actual_bessel_term_abs hβ,abs_pow]
  calc
    _≤ |C| * actualBesselTerm β |z| n * 9^n * R^(2*n+1):=by
      gcongr
    _=|C| * R*actualBesselTerm β ((9*R^2)*|z|) n:=by
      rw [actual_bessel_term_scaling,pow_add,pow_mul,mul_pow,pow_one]
      ring

def actualBesselModeTerm (β z C:ℝ) (n:ℕ) (r:ℝ):ℝ :=
  C*actualBesselTerm β z n*r^(2*n+1)
def actualBesselModeDTerm (β z C:ℝ) (n:ℕ) (r:ℝ):ℝ :=
  C*actualBesselTerm β z n*(2*(n:ℝ)+1)*r^(2*n)
def actualBesselModeDDTerm (β z C:ℝ) (n:ℕ) (r:ℝ):ℝ :=
  C*actualBesselTerm β z n*((2*(n:ℝ)+1)*(2*(n:ℝ)))*r^(2*n-1)

def actualBesselMode (β z C r:ℝ):ℝ:=∑' n,actualBesselModeTerm β z C n r
def actualBesselModeD (β z C r:ℝ):ℝ:=∑' n,actualBesselModeDTerm β z C n r
def actualBesselModeDD (β z C r:ℝ):ℝ:=∑' n,actualBesselModeDDTerm β z C n r

private lemma actual_mode_term_bound {β z C R r:ℝ} (hβ:0≤β) (hR:1≤R) (hr:|r|≤R) (n:ℕ):
    ‖actualBesselModeTerm β z C n r‖≤|C| * R*actualBesselTerm β ((9*R^2)*|z|) n:=by
  have H : |(1:ℝ)|≤(2*(n:ℝ)+1)^2:=by
    rw [abs_one]
    nlinarith [show 0≤(n:ℝ) by positivity]
  simpa [actualBesselModeTerm] using actual_bessel_weighted_bound (z:=z) (C:=C) hβ hR hr n H (p:=2*n+1) le_rfl

private lemma actual_mode_dterm_bound {β z C R r:ℝ} (hβ:0≤β) (hR:1≤R) (hr:|r|≤R) (n:ℕ):
    ‖actualBesselModeDTerm β z C n r‖≤|C| * R*actualBesselTerm β ((9*R^2)*|z|) n:=by
  have H:|2*(n:ℝ)+1|≤(2*(n:ℝ)+1)^2:=by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [show 0≤(n:ℝ) by positivity]
  exact actual_bessel_weighted_bound hβ hR hr n H (by omega : 2*n≤2*n+1)

private lemma actual_mode_ddterm_bound {β z C R r:ℝ} (hβ:0≤β) (hR:1≤R) (hr:|r|≤R) (n:ℕ):
    ‖actualBesselModeDDTerm β z C n r‖≤|C| * R*actualBesselTerm β ((9*R^2)*|z|) n:=by
  have H:|(2*(n:ℝ)+1)*(2*(n:ℝ))|≤(2*(n:ℝ)+1)^2:=by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [show 0≤(n:ℝ) by positivity]
  exact actual_bessel_weighted_bound hβ hR hr n H (by omega : 2*n-1≤2*n+1)

theorem actual_mode_summable {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    Summable (fun n=>actualBesselModeTerm β z C n r) ∧
    Summable (fun n=>actualBesselModeDTerm β z C n r) ∧
    Summable (fun n=>actualBesselModeDDTerm β z C n r):=by
  let R:=max 1 |r|
  have hR:1≤R:=le_max_left _ _
  have hr:|r|≤R:=le_max_right _ _
  have hS:= (actual_bessel_term_entire_summable hβ ((9*R^2)*|z|)).mul_left (|C| * R)
  exact ⟨Summable.of_norm_bounded hS (fun n=>actual_mode_term_bound hβ hR hr n),
    Summable.of_norm_bounded hS (fun n=>actual_mode_dterm_bound hβ hR hr n),
    Summable.of_norm_bounded hS (fun n=>actual_mode_ddterm_bound hβ hR hr n)⟩

private lemma actual_modeTerm_derivative (β z C r:ℝ) (n:ℕ):
    HasDerivAt (actualBesselModeTerm β z C n) (actualBesselModeDTerm β z C n r) r:=by
  unfold actualBesselModeTerm actualBesselModeDTerm
  convert (hasDerivAt_pow (2*n+1) r).const_mul (C*actualBesselTerm β z n) using 1
  push_cast
  ring

private lemma actual_modeDTerm_derivative (β z C r:ℝ) (n:ℕ):
    HasDerivAt (actualBesselModeDTerm β z C n) (actualBesselModeDDTerm β z C n r) r:=by
  unfold actualBesselModeDTerm actualBesselModeDDTerm
  convert (hasDerivAt_pow (2*n) r).const_mul (C*actualBesselTerm β z n*(2*(n:ℝ)+1)) using 1
  push_cast
  ring

/-- Actual globally differentiable entire normalized Bessel mode,
with termwise first/second derivatives proved from the uniform envelope. -/
theorem actual_mode_derivatives {β:ℝ} (hβ:0≤β) (z C r:ℝ):
    HasDerivAt (actualBesselMode β z C) (actualBesselModeD β z C r) r ∧
    HasDerivAt (actualBesselModeD β z C) (actualBesselModeDD β z C r) r:=by
  let R:=|r| + 1
  have hR:1≤R:=by dsimp [R];linarith [abs_nonneg r]
  have hr:r∈Ioo (-R) R:=by
    apply abs_lt.mp
    dsimp [R];linarith
  have h0:(0:ℝ)∈Ioo (-R) R:=by constructor<;>linarith
  have hS:Summable (fun n=>|C| * R*actualBesselTerm β ((9*R^2)*|z|) n):=
    (actual_bessel_term_entire_summable hβ _).mul_left _
  have hbound(t:ℝ)(ht:t∈Ioo (-R) R):|t|≤R:=(abs_lt.mpr ht).le
  have h1:=hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (isPreconnected_Ioo : IsPreconnected (Ioo (-R) R))
    (fun n t _=>actual_modeTerm_derivative β z C t n)
    (fun n t ht=>actual_mode_dterm_bound hβ hR (hbound t ht) n)
    h0 (actual_mode_summable hβ z C 0).1 hr
  have h2:=hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (isPreconnected_Ioo : IsPreconnected (Ioo (-R) R))
    (fun n t _=>actual_modeDTerm_derivative β z C t n)
    (fun n t ht=>actual_mode_ddterm_bound hβ hR (hbound t ht) n)
    h0 (actual_mode_summable hβ z C 0).2.1 hr
  exact ⟨h1,h2⟩

#print axioms actual_bessel_term_entire_summable
#print axioms actual_mode_derivatives
end
end ChasmanFreePlate
