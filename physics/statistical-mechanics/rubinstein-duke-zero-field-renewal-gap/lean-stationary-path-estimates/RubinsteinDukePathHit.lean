import RubinsteinDukeAttemptMartingale

open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem rdAttemptKernel_nonnegative (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F : Finset (Fin (n+1)) → ℝ) (hF : ∀ S, 0 ≤ F S) (S : Finset (Fin (n+1))) :
    0 ≤ rdAttemptKernel n d F S := by
  change 0 ≤ ∑ a : RDAttempt n, rdAttemptProbability d a * F (rdAttemptNext S a)
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (rdAttemptProbability_nonnegative d hd a) (hF _))

theorem rdAttemptKernel_mono (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F G : Finset (Fin (n+1)) → ℝ) (h : ∀ S, F S ≤ G S) (S : Finset (Fin (n+1))) :
    rdAttemptKernel n d F S ≤ rdAttemptKernel n d G S := by
  change (∑ a : RDAttempt n, rdAttemptProbability d a * F (rdAttemptNext S a)) ≤ ∑ a : RDAttempt n, rdAttemptProbability d a * G (rdAttemptNext S a)
  exact Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h _) (rdAttemptProbability_nonnegative d hd a))

theorem rdAttemptKernel_one (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (S : Finset (Fin (n+1))) :
    rdAttemptKernel n d (fun _ => 1) S = 1 := by
  change (∑ a : RDAttempt n, rdAttemptProbability d a * 1) = 1
  simp only [mul_one]
  exact rdAttemptProbability_sum n d hd

theorem rdProductWeight_nonnegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (S : Finset ι) : 0 ≤ rdProductWeight ρ S := by
  unfold rdProductWeight
  exact mul_nonneg (Finset.prod_nonneg (fun _ _ => hρ))
    (Finset.prod_nonneg (fun _ _ => sub_nonneg.mpr hρ'))

theorem rdExpectation_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (F G : Finset ι → ℝ) (h : ∀ S, F S ≤ G S) :
    rdExpectation ρ F ≤ rdExpectation ρ G :=
  Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (h S) (rdProductWeight_nonnegative ρ hρ hρ' S))

theorem rdOccDensity_interval (d : ℝ) (hd : 0 ≤ d) : 0 ≤ occDensity d ∧ occDensity d ≤ 1 := by
  unfold occDensity
  refine ⟨by positivity,?_⟩
  exact (div_le_iff₀ (by positivity : 0 < 2*d+1)).mpr (by linarith)

/-- Finite actual attempt-chain hit probability through the given count of future attempts,
including the starting configuration. Recursion represents first event conditioning. -/
noncomputable def rdHitProbability (n : ℕ) (d : ℝ) (bad : Finset (Fin (n+1)) → Prop)
    [DecidablePred bad] : ℕ → Finset (Fin (n+1)) → ℝ
  | 0 => fun S => if bad S then 1 else 0
  | k+1 => fun S => if bad S then 1 else
      rdAttemptKernel n d (rdHitProbability n d bad k) S

theorem rdHitProbability_bounds (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] (k : ℕ)
    (S : Finset (Fin (n+1))) :
    0 ≤ rdHitProbability n d bad k S ∧ rdHitProbability n d bad k S ≤ 1 := by
  induction k generalizing S with
  | zero =>
    simp only [rdHitProbability]
    split_ifs <;> constructor <;> norm_num
  | succ k ih =>
    simp only [rdHitProbability]
    split_ifs with h
    · norm_num
    · refine ⟨rdAttemptKernel_nonnegative n d hd _ (fun T => (ih T).1) S,?_⟩
      exact (rdAttemptKernel_mono n d hd _ (fun _ => 1) (fun T => (ih T).2) S).trans
        (rdAttemptKernel_one n d hd S).le

theorem rdHitProbability_one_step_bound (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] (k : ℕ) (S : Finset (Fin (n+1))) :
    rdHitProbability n d bad (k+1) S ≤
      (if bad S then 1 else 0) + rdAttemptKernel n d (rdHitProbability n d bad k) S := by
  rw [rdHitProbability]
  by_cases h : bad S
  · simp only [h,if_true]
    linarith only [rdAttemptKernel_nonnegative n d hd _ (fun T => (rdHitProbability_bounds n d hd bad k T).1) S]
  · simp [h]

/-- The exact stationary product expectation of the embedded-chain probability of
ever visiting bad through k attempts is at most (k+1) times the one-time probability.
This requires no independence of the visits. -/
theorem rd_stationary_hit_probability_bound (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] (k : ℕ) :
    rdExpectation (occDensity d) (rdHitProbability n d bad k) ≤
      ((k:ℝ)+1) * rdExpectation (occDensity d) (fun S => if bad S then 1 else 0) := by
  have hρ := rdOccDensity_interval d hd
  induction k with
  | zero =>
    rw [rdHitProbability]; simp
  | succ k ih =>
    have h := rdExpectation_mono (occDensity d) hρ.1 hρ.2
      (rdHitProbability n d bad (k+1))
      ((fun S => if bad S then 1 else 0) + rdAttemptKernel n d (rdHitProbability n d bad k))
      (rdHitProbability_one_step_bound n d hd bad k)
    rw [map_add,rdAttemptKernel_preserves_stationary n d hd] at h
    push_cast
    linarith

theorem rd_stationary_hit_probability_bounds (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] (k : ℕ) :
    0 ≤ rdExpectation (occDensity d) (rdHitProbability n d bad k) ∧
      rdExpectation (occDensity d) (rdHitProbability n d bad k) ≤ 1 := by
  have hρ := rdOccDensity_interval d hd
  have hlo := rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _ => 0)
    (rdHitProbability n d bad k) (fun S => (rdHitProbability_bounds n d hd bad k S).1)
  have hhi := rdExpectation_mono (occDensity d) hρ.1 hρ.2 (rdHitProbability n d bad k)
    (fun _ => 1) (fun S => (rdHitProbability_bounds n d hd bad k S).2)
  have hzero : rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _ => 0) = 0 := map_zero _
  exact ⟨hzero ▸ hlo, (rdExpectation_one (ι:=Fin (n+1)) (occDensity d)) ▸ hhi⟩

end RubinsteinDuke

#print axioms RubinsteinDuke.rdHitProbability_bounds
#print axioms RubinsteinDuke.rd_stationary_hit_probability_bound
#print axioms RubinsteinDuke.rd_stationary_hit_probability_bounds
