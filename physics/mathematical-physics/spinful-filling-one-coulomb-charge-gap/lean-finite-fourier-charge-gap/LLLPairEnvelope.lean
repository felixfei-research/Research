import LLLDerivativeEnvelope
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open MeasureTheory
namespace LLLCharge
noncomputable section

def pairDeriv : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,j,l,x => oscillator j x*oscillator l x
  | k+1,j,l,x =>
    ((if j=0 then 0 else oscStep (j-1)*pairDeriv k (j-1) l x) -
      oscStep j*pairDeriv k (j+1) l x) +
    ((if l=0 then 0 else oscStep (l-1)*pairDeriv k j (l-1) x) -
      oscStep l*pairDeriv k j (l+1) x)

theorem pairDeriv_hasDerivAt (k j l : ℕ) (x : ℝ) :
    HasDerivAt (pairDeriv k j l) (pairDeriv (k+1) j l x) x := by
  induction k generalizing j l with
  | zero =>
    have E := ((oscillator_derivative_all j x).mul (oscillator_derivative_all l x))
    dsimp only [pairDeriv]
    convert E using 1
    split <;> split <;> simp_all <;> ring
  | succ k ih =>
    have H (j l : ℕ) : HasDerivAt (fun x =>
        if j=0 then 0 else oscStep (j-1)*pairDeriv k (j-1) l x)
        (if j=0 then 0 else oscStep (j-1)*pairDeriv (k+1) (j-1) l x) x := by
      by_cases H : j=0
      · simpa only [H,if_true] using hasDerivAt_const x (0:ℝ)
      · simp only [H,if_false]
        exact (ih _ _).const_mul _
    have K (j l : ℕ) : HasDerivAt (fun x =>
        if l=0 then 0 else oscStep (l-1)*pairDeriv k j (l-1) x)
        (if l=0 then 0 else oscStep (l-1)*pairDeriv (k+1) j (l-1) x) x := by
      by_cases H : l=0
      · simpa only [H,if_true] using hasDerivAt_const x (0:ℝ)
      · simp only [H,if_false]
        exact (ih _ _).const_mul _
    exact ((H j l).sub ((ih (j+1) l).const_mul _)).add
      ((K j l).sub ((ih j (l+1)).const_mul _))

def pairFn (j l : ℕ) (x : ℝ) : ℂ := (oscillator j x * oscillator l x : ℝ)

theorem pair_iteratedDeriv (k j l : ℕ) :
    iteratedDeriv k (pairFn j l) = fun x => (pairDeriv k j l x : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    exact (pairDeriv_hasDerivAt k j l x).ofReal_comp.deriv

theorem pair_contDiff (j l N : ℕ) : ContDiff ℝ N (pairFn j l) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro k _
    rw [pair_iteratedDeriv]
    exact continuous_iff_continuousAt.mpr fun x =>
      (pairDeriv_hasDerivAt k j l x).ofReal_comp.continuousAt
  · intro k _
    rw [pair_iteratedDeriv]
    exact fun x => (pairDeriv_hasDerivAt k j l x).ofReal_comp.differentiableAt

theorem pair_derivative_gaussian_bound (k j l N : ℕ) (hj : j+k≤N) (hl : l+k≤N)
    (x : ℝ) :
    |pairDeriv k j l x| ≤ (4*((N:ℝ)+1))^k *
      (oscEnvelopeConstant N * Real.exp (-oscEnvelopeRate N*x^2))^2 := by
  induction k generalizing j l with
  | zero =>
    simp only [pairDeriv,pow_zero,one_mul,abs_mul]
    rw [pow_two]
    exact mul_le_mul ((oscillator_abs_gaussian_envelope j x).trans (oscEnvelope_mono (by omega) x))
      ((oscillator_abs_gaussian_envelope l x).trans (oscEnvelope_mono (by omega) x))
      (abs_nonneg _) (by unfold oscEnvelopeConstant; positivity)
  | succ k ih =>
    let A := (4*((N:ℝ)+1))^k *
      (oscEnvelopeConstant N * Real.exp (-oscEnvelopeRate N*x^2))^2
    have hA : 0≤A := by dsimp [A]; positivity
    have scale (m : ℕ) (hm : m≤N) (z : ℝ) (hz : |z|≤A) :
        |oscStep m*z|≤((N:ℝ)+1)*A := by
      rw [abs_mul,abs_of_nonneg (show 0≤oscStep m from Real.sqrt_nonneg _)]
      exact mul_le_mul (step_le hm) hz (abs_nonneg _) (by positivity)
    have h1 : |if j=0 then 0 else oscStep (j-1)*pairDeriv k (j-1) l x| ≤
        ((N:ℝ)+1)*A := by
      split
      · simpa using (mul_nonneg (by positivity : 0≤(N:ℝ)+1) hA)
      · exact scale _ (by omega) _ (ih _ _ (by omega) (by omega))
    have h2 := scale j (by omega) _ (ih (j+1) l (by omega) (by omega))
    have h3 : |if l=0 then 0 else oscStep (l-1)*pairDeriv k j (l-1) x| ≤
        ((N:ℝ)+1)*A := by
      split
      · simpa using (mul_nonneg (by positivity : 0≤(N:ℝ)+1) hA)
      · exact scale _ (by omega) _ (ih _ _ (by omega) (by omega))
    have h4 := scale l (by omega) _ (ih j (l+1) (by omega) (by omega))
    rw [pairDeriv]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2))
      ((abs_sub _ _).trans (add_le_add h3 h4))).trans_eq ?_)
    dsimp [A]
    rw [pow_succ]
    ring

#print axioms pair_derivative_gaussian_bound
end
end LLLCharge
