import RubinsteinDukePathHit
import Mathlib.Analysis.SpecificLimits.Normed

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdPoissonTerm (lam : ℝ) (k : ℕ) : ℝ := lam^k/k.factorial
noncomputable def rdPoissonNormalizer (lam : ℝ) : ℝ := ∑' k : ℕ, rdPoissonTerm lam k

/-- Poisson law, written using the normalizing exponential series itself. -/
noncomputable def rdPoissonMass (lam : ℝ) (k : ℕ) : ℝ :=
  rdPoissonTerm lam k / rdPoissonNormalizer lam

theorem rdPoissonTerm_summable (lam : ℝ) : Summable (rdPoissonTerm lam) :=
  Real.summable_pow_div_factorial lam

theorem rdPoissonTerm_nonnegative (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ rdPoissonTerm lam k := by unfold rdPoissonTerm; positivity

theorem rdPoissonNormalizer_pos (lam : ℝ) (hlam : 0 ≤ lam) :
    0 < rdPoissonNormalizer lam := by
  have hh := (rdPoissonTerm_summable lam).le_tsum 0 (fun k _ => rdPoissonTerm_nonnegative lam hlam k)
  have h0 : rdPoissonTerm lam 0 = 1 := by simp [rdPoissonTerm]
  rw [h0] at hh
  exact zero_lt_one.trans_le hh

theorem rdPoissonMass_nonnegative (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    0 ≤ rdPoissonMass lam k :=
  div_nonneg (rdPoissonTerm_nonnegative lam hlam k) (rdPoissonNormalizer_pos lam hlam).le

theorem rdPoissonMass_summable (lam : ℝ) : Summable (rdPoissonMass lam) :=
  (rdPoissonTerm_summable lam).div_const _

theorem rdPoissonMass_total (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑' k : ℕ, rdPoissonMass lam k = 1 := by
  unfold rdPoissonMass
  rw [tsum_div_const]
  exact div_self (rdPoissonNormalizer_pos lam hlam).ne'

theorem rdPoisson_count_shift (lam : ℝ) (k : ℕ) :
    ((k+1:ℕ):ℝ)*rdPoissonTerm lam (k+1) = lam*rdPoissonTerm lam k := by
  unfold rdPoissonTerm
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hk : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  have hf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem rdPoissonCount_summable (lam : ℝ) :
    Summable (fun k : ℕ => (k:ℝ)*rdPoissonMass lam k) := by
  have hs : Summable (fun k : ℕ => lam*rdPoissonMass lam k) := (rdPoissonMass_summable lam).mul_left _
  rw [← summable_nat_add_iff 1]
  have hh (k : ℕ) : ((k+1:ℕ):ℝ)*rdPoissonMass lam (k+1) = lam*rdPoissonMass lam k := by
    unfold rdPoissonMass
    rw [← mul_div_assoc,rdPoisson_count_shift,mul_div_assoc]
  simp_rw [hh]
  exact hs

theorem rdPoissonCount_mean (lam : ℝ) (hlam : 0 ≤ lam) :
    (∑' k : ℕ, (k:ℝ)*rdPoissonMass lam k) = lam := by
  rw [(rdPoissonCount_summable lam).tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  have hh (k : ℕ) : ((k+1:ℕ):ℝ)*rdPoissonMass lam (k+1) = lam*rdPoissonMass lam k := by
    unfold rdPoissonMass
    rw [← mul_div_assoc,rdPoisson_count_shift,mul_div_assoc]
  simp_rw [hh]
  rw [tsum_mul_left,rdPoissonMass_total lam hlam,mul_one]

/-- Stationary probability of seeing the bad set, after mixing the exact finite-attempt
hitting probabilities with an independent Poisson attempt count of parameter lam. -/
noncomputable def rdPoissonHit (n : ℕ) (d lam : ℝ)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] : ℝ :=
  ∑' k : ℕ, rdPoissonMass lam k *
    rdExpectation (occDensity d) (rdHitProbability n d bad k)

theorem rd_stochastic_path_union_bound (n : ℕ) (d lam : ℝ) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] :
    rdPoissonHit n d lam bad ≤
      (1+lam)*rdExpectation (occDensity d) (fun S => if bad S then 1 else 0) := by
  let p := rdExpectation (occDensity d) (fun S : Finset (Fin (n+1)) => if bad S then 1 else 0)
  have h0 (k : ℕ) := rd_stationary_hit_probability_bounds n d hd bad k
  have hp : 0 ≤ p := by
    have h := (h0 0).1
    exact h
  have hs : Summable (fun k : ℕ => rdPoissonMass lam k *
      rdExpectation (occDensity d) (rdHitProbability n d bad k)) :=
    (rdPoissonMass_summable lam).of_nonneg_of_le
      (fun k => mul_nonneg (rdPoissonMass_nonnegative lam hlam k) (h0 k).1)
      (fun k => mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hlam k) (h0 k).2)
  have hsum : Summable (fun k : ℕ => rdPoissonMass lam k*((k:ℝ)+1)) := by
    have h := (rdPoissonCount_summable lam).add (rdPoissonMass_summable lam)
    convert h using 1
    funext k
    ring
  have hsum' : Summable (fun k : ℕ => rdPoissonMass lam k*((k:ℝ)+1)*p) := hsum.mul_right p
  have hbound := hs.tsum_le_tsum
    (fun k => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rd_stationary_hit_probability_bound n d hd bad k)
        (rdPoissonMass_nonnegative lam hlam k)) hsum'
  unfold rdPoissonHit
  rw [tsum_mul_right] at hbound
  have htotal : (∑' k : ℕ, rdPoissonMass lam k*((k:ℝ)+1)) = 1+lam := by
    have he (k : ℕ) : rdPoissonMass lam k*((k:ℝ)+1) = (k:ℝ)*rdPoissonMass lam k+rdPoissonMass lam k := by ring
    simp_rw [he]
    rw [(rdPoissonCount_summable lam).tsum_add (rdPoissonMass_summable lam),
      rdPoissonCount_mean lam hlam,rdPoissonMass_total lam hlam]
    ring
  rw [htotal] at hbound
  exact hbound

/-- The exact time-horizon count law has parameter Λ t, where Λ is the total attempt rate.
The finite stationary one-time probability controls all attempts in the interval. -/
theorem rd_stationary_time_hit_bound (n : ℕ) (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] :
    rdPoissonHit n d (rdAttemptTotalRate n d*t) bad ≤
      (1+rdAttemptTotalRate n d*t) * rdExpectation (occDensity d) (fun S => if bad S then 1 else 0) :=
  rd_stochastic_path_union_bound n d _ hd (mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht) bad

end RubinsteinDuke

#print axioms RubinsteinDuke.rdPoissonMass_total
#print axioms RubinsteinDuke.rdPoissonCount_mean
#print axioms RubinsteinDuke.rd_stochastic_path_union_bound
#print axioms RubinsteinDuke.rd_stationary_time_hit_bound
