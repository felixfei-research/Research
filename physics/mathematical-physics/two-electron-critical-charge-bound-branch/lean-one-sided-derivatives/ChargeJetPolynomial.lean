import ChargeCauchyJet
import QuasimodeResidual
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set Filter Topology
namespace CriticalChargeJets

theorem analytic_iterate {f : ℂ→ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem real_part_deriv {f : ℂ→ℂ} {x : ℝ} (hf : DifferentiableAt ℂ f (x:ℂ)) :
    deriv (fun y : ℝ => (f (y:ℂ)).re) x = (deriv f (x:ℂ)).re := by
  have hd := hf.hasDerivAt.comp_ofReal
  have hL := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  exact hL.deriv

theorem real_part_iterate {f : ℂ→ℂ} {x : ℝ} (hf : AnalyticAt ℂ f (x:ℂ)) (n : ℕ) :
    iteratedDeriv n (fun y : ℝ => (f (y:ℂ)).re) x = (iteratedDeriv n f (x:ℂ)).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have hq : (iteratedDeriv n (fun y : ℝ => (f (y:ℂ)).re)) =ᶠ[𝓝 x]
        (fun y : ℝ => (iteratedDeriv n f (y:ℂ)).re) := by
      have H : ∀ᶠ y : ℝ in 𝓝 x, AnalyticAt ℂ f (y:ℂ) :=
        Complex.continuous_ofReal.continuousAt.eventually hf.eventually_analyticAt
      exact H.mono (fun y hy => ih hy)
    rw [hq.deriv_eq]
    exact real_part_deriv (analytic_iterate hf n).differentiableAt

noncomputable def chargePolynomial {R : Type*} [Semiring R] (e : ℕ→R) (n : ℕ) : Polynomial R :=
  ∑ k∈Finset.range n, Polynomial.monomial (k+1) (e (k+1))

theorem chargePolynomial_eval {R : Type*} [CommRing R] (e : ℕ→R) (n : ℕ) (z : R) :
    (chargePolynomial e n).eval z = Quasimode.Λ e z n := by
  simp [chargePolynomial,Quasimode.Λ,mul_comm,Polynomial.eval_finset_sum]

theorem chargePolynomial_coeff {R : Type*} [Semiring R] (e : ℕ→R) (n k : ℕ) :
    (chargePolynomial e n).coeff k = if 0<k ∧ k≤n then e k else 0 := by
  classical
  rw [chargePolynomial,Polynomial.finset_sum_coeff]
  by_cases hk : 0<k ∧ k≤n
  · rw [if_pos hk,Finset.sum_eq_single (k-1)]
    · have h : k-1+1=k := by omega
      rw [h]; simp [Polynomial.coeff_monomial]
    · intro b hb hbk
      rw [Polynomial.coeff_monomial,if_neg]
      omega
    · intro h
      exact False.elim (h (Finset.mem_range.2 (by omega)))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Polynomial.coeff_monomial,if_neg]
    have h := Finset.mem_range.1 hb
    omega

theorem polynomial_iterated_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (p : Polynomial 𝕜) (k : ℕ) :
    iteratedDeriv k (fun z=>p.eval z) = (fun z=>(Polynomial.derivative^[k] p).eval z) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      funext x
      exact Polynomial.deriv _

theorem polynomial_exact_zero_jet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (e : ℕ→𝕜) {n k : ℕ} (hk : k≤n) :
    iteratedDeriv k (fun z=>Quasimode.Λ e z n) 0 =
      if k=0 then 0 else (k.factorial:𝕜)*e k := by
  have hf : (fun z => Quasimode.Λ e z n) = fun z => (chargePolynomial e n).eval z :=
    funext (fun z => (chargePolynomial_eval e n z).symm)
  rw [hf,polynomial_iterated_eval]
  change ((Polynomial.derivative^[k]) (chargePolynomial e n)).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,
    zero_add,Nat.descFactorial_self,chargePolynomial_coeff]
  by_cases h : k=0
  · subst k; simp
  · simp [h,Nat.pos_of_ne_zero h,hk,nsmul_eq_mul]

end CriticalChargeJets
