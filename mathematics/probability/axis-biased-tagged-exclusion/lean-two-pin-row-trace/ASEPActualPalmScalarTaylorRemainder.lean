import ASEPActualPalmScalarTaylorAnalytic
import Mathlib.Analysis.Calculus.Taylor
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmTaylorWithinEvalSum (F:ℝ→ℝ) (a b:ℝ) (s:Set ℝ) (n:ℕ):
    taylorWithinEval F n s a b=
      ∑j∈Finset.range (n+1),iteratedDerivWithin j F s a/(j.factorial:ℝ)*(b-a)^j:=by
  induction n with
  | zero=>simp [taylorWithinEval,taylorWithin,taylorCoeffWithin,iteratedDerivWithin_zero]
  | succ n ih=>
      rw [taylorWithinEval_succ,ih,Finset.sum_range_succ (n:=n+1)]
      simp only [smul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem actualPalmTaylorWithinToOrdinary (F:ℝ→ℝ) (a b:ℝ) (hab:a<b)
    (hF:∀x∈Icc a b,ContDiffAt ℝ ⊤ F x) (n:ℕ):
    taylorWithinEval F n (Icc a b) a b=
      ∑j∈Finset.range (n+1),iteratedDeriv j F a/(j.factorial:ℝ)*(b-a)^j:=by
  rw [actualPalmTaylorWithinEvalSum]
  apply Finset.sum_congr rfl;intro j _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) ((hF a ⟨le_rfl,hab.le⟩).of_le le_top) ⟨le_rfl,hab.le⟩]

theorem actualPalmScalarTaylorRemainderForward (F:ℝ→ℝ) (a b:ℝ) (hab:a≤b)
    (hF:∀x∈Icc a b,ContDiffAt ℝ ⊤ F x) (m:ℕ) (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (hDer:∀n:ℕ,∀x∈Icc a b,|iteratedDeriv n F x|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ)) (k:ℕ):
    |F b-∑n∈Finset.range k,iteratedDeriv n F a/(n.factorial:ℝ)*(b-a)^n|≤
      K*actualPalmTaylorEnvelope m (C*(b-a)) k:=by
  cases k with
  | zero=>
      simpa [actualPalmTaylorEnvelope,iteratedDeriv_zero,Nat.factorial_ne_zero] using hDer 0 b ⟨hab,le_rfl⟩
  | succ k=>
    by_cases hEq:a=b
    · subst b
      rw [Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero,actualPalmTaylorEnvelope,hK,hC,Nat.factorial_ne_zero]
      · intro n _ hn
        simp [zero_pow hn]
      · simp
    · have hab':a<b:=lt_of_le_of_ne hab hEq
      have hcont:ContDiffOn ℝ ⊤ F (Icc a b):=fun x hx=>(hF x hx).contDiffWithinAt
      obtain ⟨x,hx,hr⟩:=taylor_mean_remainder_lagrange hab' (hcont.of_le le_top)
        ((hcont.differentiableOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc hab')).mono Ioo_subset_Icc_self)
      rw [actualPalmTaylorWithinToOrdinary F a b hab' hF k,iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc hab') ((hF x (Ioo_subset_Icc_self hx)).of_le le_top) (Ioo_subset_Icc_self hx)] at hr
      rw [hr,abs_div,abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg (by positivity:0≤((k+1).factorial:ℝ))]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hDer (k+1) x (Ioo_subset_Icc_self hx)) (pow_nonneg (sub_nonneg.mpr hab) _)) (by positivity)).trans_eq
      unfold actualPalmTaylorEnvelope
      rw [mul_pow]
      have hm:(m.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero m
      have hk:((k+1).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (k+1)
      field_simp

#print axioms actualPalmTaylorWithinToOrdinary
#print axioms actualPalmScalarTaylorRemainderForward
end
end ASEPTwoPin
