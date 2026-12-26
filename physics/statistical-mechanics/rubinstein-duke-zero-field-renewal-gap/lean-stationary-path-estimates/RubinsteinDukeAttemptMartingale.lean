import RubinsteinDukeActualAttempts

open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdAttemptTotalRate (n : ℕ) (d : ℝ) : ℝ := (n:ℝ)+2*(2*d+1)

theorem rdAttemptTotalRate_pos (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 < rdAttemptTotalRate n d := by unfold rdAttemptTotalRate; positivity

noncomputable def rdAttemptProbability {n : ℕ} (d : ℝ) (a : RDAttempt n) : ℝ :=
  rdAttemptRate d a / rdAttemptTotalRate n d

theorem rdAttemptProbability_nonnegative {n : ℕ} (d : ℝ) (hd : 0 ≤ d) (a : RDAttempt n) :
    0 ≤ rdAttemptProbability d a :=
  div_nonneg (rdAttemptRate_nonneg d hd a) (rdAttemptTotalRate_pos n d hd).le

theorem rdAttemptProbability_sum (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    ∑ a : RDAttempt n, rdAttemptProbability d a = 1 := by
  unfold rdAttemptProbability
  rw [← Finset.sum_div,rdAttemptRate_total]
  change rdAttemptTotalRate n d / rdAttemptTotalRate n d = 1
  exact div_self (rdAttemptTotalRate_pos n d hd).ne'

theorem rdAttemptProbability_mean (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (S : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n, rdAttemptProbability d a * rdAttemptCurrentIncrement d S a = 0 := by
  unfold rdAttemptProbability
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div,rdAttempt_current_drift_zero n d hd S,zero_div]

theorem rdAttemptProbability_square (n : ℕ) (d : ℝ) (S : Finset (Fin (n+1))) :
    ∑ a : RDAttempt n, rdAttemptProbability d a * (rdAttemptCurrentIncrement d S a)^2 =
      rdBracketDensity n d S / rdAttemptTotalRate n d := by
  unfold rdAttemptProbability
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div,rdAttempt_current_square_rate]

noncomputable def rdAttemptKernel (n : ℕ) (d : ℝ) :
    (Finset (Fin (n+1)) → ℝ) →ₗ[ℝ] (Finset (Fin (n+1)) → ℝ) where
  toFun F S := ∑ a : RDAttempt n, rdAttemptProbability d a * F (rdAttemptNext S a)
  map_add' F G := by funext S; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a F := by
    funext S
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

theorem rdAttemptKernel_actual_generator (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F : Finset (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) :
    rdAttemptKernel n d F S - F S =
      actualOccupancyGenerator n d F S / rdAttemptTotalRate n d := by
  rw [← rdAttempt_generator_is_actual n d S F,Finset.sum_div]
  have h (a : RDAttempt n) :
      rdAttemptRate d a * (F (rdAttemptNext S a)-F S) / rdAttemptTotalRate n d =
        rdAttemptProbability d a * F (rdAttemptNext S a) - rdAttemptProbability d a * F S := by
    unfold rdAttemptProbability
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]
  rfl

theorem rdAttemptKernel_preserves_stationary (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (F : Finset (Fin (n+1)) → ℝ) :
    rdExpectation (occDensity d) (rdAttemptKernel n d F) =
      rdExpectation (occDensity d) F := by
  have h : rdAttemptKernel n d F - F =
      (1/rdAttemptTotalRate n d) • actualOccupancyGenerator n d F := by
    funext S
    rw [Pi.sub_apply,rdAttemptKernel_actual_generator n d hd F]
    simp [div_eq_mul_inv,mul_comm]
  have hh := congrArg (rdExpectation (occDensity d)) h
  rw [map_sub,map_smul,rd_product_weight_stationary_actual_occupancy n d hd F] at hh
  simp at hh
  exact sub_eq_zero.mp hh

/-- Augmented attempt state carrying weighted current and its predictable accumulated
one-attempt square compensator. The next law is prescribed by the actual rates. -/
structure RDCurrentState (n : ℕ) where
  occupation : Finset (Fin (n+1))
  current : ℝ
  quadraticCompensator : ℝ

noncomputable def rdAttemptCurrentNext {n : ℕ} (d : ℝ) (X : RDCurrentState n) (a : RDAttempt n) :
    RDCurrentState n :=
  ⟨rdAttemptNext X.occupation a,
    X.current+rdAttemptCurrentIncrement d X.occupation a,
    X.quadraticCompensator+rdBracketDensity n d X.occupation/rdAttemptTotalRate n d⟩

noncomputable def rdCurrentKernel (n : ℕ) (d : ℝ) :
    (RDCurrentState n → ℝ) →ₗ[ℝ] (RDCurrentState n → ℝ) where
  toFun F X := ∑ a : RDAttempt n, rdAttemptProbability d a * F (rdAttemptCurrentNext d X a)
  map_add' F G := by funext X; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a F := by
    funext X
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Exact finite conditional first-moment law: the current is a martingale under the
normalized actual attempt kernel. -/
theorem rdCurrentKernel_current_harmonic (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    rdCurrentKernel n d (fun X => X.current) = (fun X => X.current) := by
  funext X
  change (∑ a : RDAttempt n, rdAttemptProbability d a *
    (X.current+rdAttemptCurrentIncrement d X.occupation a)) = X.current
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul,
      rdAttemptProbability_mean n d hd X.occupation,add_zero]

/-- The square minus its actual one-attempt conditional square-rate compensation
is harmonic under the same physical attempt law. -/
theorem rdCurrentKernel_compensated_square_harmonic (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    rdCurrentKernel n d (fun X => X.current^2-X.quadraticCompensator) =
      (fun X => X.current^2-X.quadraticCompensator) := by
  funext X
  let v := rdBracketDensity n d X.occupation/rdAttemptTotalRate n d
  change (∑ a : RDAttempt n, rdAttemptProbability d a *
    ((X.current+rdAttemptCurrentIncrement d X.occupation a)^2-(X.quadraticCompensator+v))) =
      X.current^2-X.quadraticCompensator
  have hh (a : RDAttempt n) :
      rdAttemptProbability d a * ((X.current+rdAttemptCurrentIncrement d X.occupation a)^2-
        (X.quadraticCompensator+v)) =
      rdAttemptProbability d a * (X.current^2-X.quadraticCompensator-v)+
      (2*X.current)*(rdAttemptProbability d a * rdAttemptCurrentIncrement d X.occupation a)+
      rdAttemptProbability d a * (rdAttemptCurrentIncrement d X.occupation a)^2 := by ring
  simp_rw [hh]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
      rdAttemptProbability_sum n d hd,rdAttemptProbability_mean n d hd X.occupation,
      rdAttemptProbability_square]
  unfold v
  ring

/-- Iterating the actual attempt law gives conditional future expectations from any
specified augmented state at any finite attempt index. -/
noncomputable def rdCurrentIter (n : ℕ) (d : ℝ) (k : ℕ) (F : RDCurrentState n → ℝ) :
    RDCurrentState n → ℝ :=
  match k with
  | 0 => F
  | k+1 => rdCurrentKernel n d (rdCurrentIter n d k F)

theorem rdCurrentIter_harmonic (n : ℕ) (d : ℝ) (k : ℕ) (F : RDCurrentState n → ℝ)
    (h : rdCurrentKernel n d F = F) : rdCurrentIter n d k F = F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rdCurrentIter,ih,h]

theorem rdCurrentIter_martingale_moments (n : ℕ) (d : ℝ) (hd : 0 ≤ d) (k : ℕ)
    (X : RDCurrentState n) :
    rdCurrentIter n d k (fun Y => Y.current) X = X.current ∧
      rdCurrentIter n d k (fun Y => Y.current^2-Y.quadraticCompensator) X =
        X.current^2-X.quadraticCompensator := by
  exact ⟨congrFun (rdCurrentIter_harmonic n d k _ (rdCurrentKernel_current_harmonic n d hd)) X,
    congrFun (rdCurrentIter_harmonic n d k _ (rdCurrentKernel_compensated_square_harmonic n d hd)) X⟩

end RubinsteinDuke

#print axioms RubinsteinDuke.rdAttemptKernel_actual_generator
#print axioms RubinsteinDuke.rdAttemptKernel_preserves_stationary
#print axioms RubinsteinDuke.rdCurrentKernel_current_harmonic
#print axioms RubinsteinDuke.rdCurrentKernel_compensated_square_harmonic
#print axioms RubinsteinDuke.rdCurrentIter_martingale_moments
