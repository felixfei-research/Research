import LaughlinActualWedgeTransport
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Set MeasureTheory
noncomputable section
namespace LaughlinSlowField

def rateWeight (n : ℕ) (x : ℝ) : ℝ := x^n*Real.exp (-(4/3*x))
def moment (n : ℕ) : ℝ := ∫ x in Ioi (0:ℝ), rateWeight n x

theorem moment_integrable (n : ℕ) : IntegrableOn (rateWeight n) (Ioi 0) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (p := 1) (b := 4/3)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1<(n:ℝ)) (by norm_num : (1:ℝ)≤1) (by norm_num : (0:ℝ)<4/3)
  simpa [rateWeight,Real.rpow_natCast,Real.rpow_one] using h

/-- Actual Gamma integral at the original rate 4/3. -/
theorem actual_rate_moment (n : ℕ) : moment n=(n.factorial:ℝ)*(3/4)^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (r := 4/3)
    (by positivity) (by norm_num)
  rw [show ((n:ℝ)+1)-1=(n:ℝ) by ring] at h
  simp only [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast; ring] at h
  simp only [Real.rpow_natCast] at h
  unfold moment rateWeight
  rw [h]
  ring

/-- The integrand in Eq.(qn), with n=0 interpreted as zero for the n²/x term. -/
def threeIntegrand (n : ℕ) (x : ℝ) : ℝ :=
    rateWeight n x*((n:ℝ)^2/x+(4/3)*((n:ℝ)-1)+(4/9)*x)

def qCoeff (n : ℕ) : ℝ := (4/3)*(-1:ℝ)^n*(2/3)^n/(n.factorial:ℝ)
def qFull (n : ℕ) : ℝ := qCoeff n*(∫ x in Ioi (0:ℝ), threeIntegrand n x)

theorem actual_three_integrand_split (k : ℕ) (x : ℝ) (hx : 0<x) :
    threeIntegrand (k+1) x =
      ((k:ℝ)+1)^2*rateWeight k x+((4/3)*(k:ℝ))*rateWeight (k+1) x+
        (4/9)*rateWeight (k+2) x := by
  unfold threeIntegrand rateWeight
  push_cast
  rw [pow_succ x k,show k+2=(k+1)+1 by omega,pow_succ x (k+1),pow_succ x k]
  field_simp [hx.ne']
  ring

theorem actual_three_integrand_integrable (n : ℕ) :
    IntegrableOn (threeIntegrand n) (Ioi 0) volume := by
  cases n with
  | zero =>
    have h0 := (moment_integrable 0).const_mul (-4/3:ℝ)
    have h1 := (moment_integrable 1).const_mul (4/9:ℝ)
    have hj := h0.add h1
    apply hj.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    dsimp [threeIntegrand,rateWeight]
    norm_num
    ring
  | succ k =>
    have h0 := (moment_integrable k).const_mul (((k:ℝ)+1)^2)
    have h1 := (moment_integrable (k+1)).const_mul ((4/3)*(k:ℝ))
    have h2 := (moment_integrable (k+2)).const_mul (4/9:ℝ)
    apply ((h0.add h1).add h2).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    exact (actual_three_integrand_split k x hx).symm

/-- Exact original coefficient q_n(∞)=(3n−1)(−1/2)^n for every n,
including the n=0 interpretation in the paper. -/
theorem actual_three_body_coefficient (n : ℕ) :
    qFull n=(3*(n:ℝ)-1)*(-1/2:ℝ)^n := by
  cases n with
  | zero =>
    have he : (∫ x in Ioi (0:ℝ), threeIntegrand 0 x)=
      (∫ x in Ioi (0:ℝ),(-4/3)*rateWeight 0 x+(4/9)*rateWeight 1 x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp [threeIntegrand,rateWeight]
      norm_num
      ring
    unfold qFull
    rw [he,integral_add ((moment_integrable 0).const_mul _) ((moment_integrable 1).const_mul _)]
    simp only [integral_const_mul]
    change qCoeff 0*((-4/3)*moment 0+(4/9)*moment 1)=_
    rw [actual_rate_moment,actual_rate_moment]
    norm_num [qCoeff]
  | succ k =>
    have he : (∫ x in Ioi (0:ℝ), threeIntegrand (k+1) x)=
      (∫ x in Ioi (0:ℝ),((k:ℝ)+1)^2*rateWeight k x+((4/3)*(k:ℝ))*rateWeight (k+1) x+
        (4/9)*rateWeight (k+2) x) := by
      exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => actual_three_integrand_split k x hx)
    unfold qFull
    rw [he]
    have hi0 := (moment_integrable k).const_mul (((k:ℝ)+1)^2)
    have hi1 := (moment_integrable (k+1)).const_mul ((4/3)*(k:ℝ))
    have hi2 := (moment_integrable (k+2)).const_mul (4/9:ℝ)
    have ha := integral_add (hi0.add hi1) hi2
    have hb := integral_add hi0 hi1
    simp only [Pi.add_apply] at ha hb
    rw [ha,hb]
    simp only [integral_const_mul]
    change qCoeff (k+1)*(((k:ℝ)+1)^2*moment k+4/3*(k:ℝ)*moment (k+1)+(4/9)*moment (k+2))=_
    rw [actual_rate_moment,actual_rate_moment,actual_rate_moment]
    unfold qCoeff
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hk : 0<(k:ℝ)+1 := by positivity
    have hfac : (k.factorial:ℝ)≠0 := by positivity
    field_simp [hk.ne',hfac]
    ring_nf
    have hpow : (-1:ℝ)^k*(2/3)^k*(3/4)^k=(-1/2)^k := by
      rw [← mul_pow,← mul_pow]
      norm_num
    nlinarith only [hpow,congrArg (fun x : ℝ => (k:ℝ)*x) hpow]

/-- Exact nonnegative bracket for all positive degrees, hence no cancellation
when truncating the integral at a finite radius. -/
theorem actual_three_integrand_nonnegative (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : 0<x) :
    0≤threeIntegrand n x := by
  unfold threeIntegrand rateWeight
  have hnr : 1≤(n:ℝ) := by exact_mod_cast hn
  have hd : 0≤(n:ℝ)-1 := sub_nonneg.mpr hnr
  positivity

def negativeTailTerm (n : ℕ) : ℝ := (3/2)*(3*(n:ℝ)-1)*(n+1)*(1/2:ℝ)^n
def tailTelescoping (n : ℕ) : ℝ := (6*(n:ℝ)^2+12*n+14)*(1/2:ℝ)^n

/-- The manuscript's negative odd-degree tail is controlled by a true
telescoping expression; every finite truncation past 15 has the same
uniform bound 61/4096. -/
theorem actual_tail_telescope (n : ℕ) :
    tailTelescoping n=negativeTailTerm n+tailTelescoping (n+2) := by
  unfold tailTelescoping negativeTailTerm
  push_cast
  rw [pow_add]
  norm_num
  ring

theorem actual_tail_finite_bound (N : ℕ) :
    (∑ k∈Finset.range N,negativeTailTerm (17+2*k)) ≤ 61/4096 := by
  have hs : ∀ N : ℕ,
      (∑ k∈Finset.range N,negativeTailTerm (17+2*k))+tailTelescoping (17+2*N)=tailTelescoping 17 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := actual_tail_telescope (17+2*N)
      have e : 17+2*(N+1)=17+2*N+2 := by omega
      rw [e]
      linarith
  have hp : 0≤tailTelescoping (17+2*N) := by unfold tailTelescoping; positivity
  have h := hs N
  have h17 : tailTelescoping 17=61/4096 := by norm_num [tailTelescoping]
  linarith

#print axioms LaughlinSlowField.actual_rate_moment
#print axioms LaughlinSlowField.actual_three_integrand_split
#print axioms LaughlinSlowField.actual_three_integrand_integrable
#print axioms LaughlinSlowField.actual_three_body_coefficient
#print axioms LaughlinSlowField.actual_three_integrand_nonnegative
#print axioms LaughlinSlowField.actual_tail_telescope
#print axioms LaughlinSlowField.actual_tail_finite_bound
end LaughlinSlowField
