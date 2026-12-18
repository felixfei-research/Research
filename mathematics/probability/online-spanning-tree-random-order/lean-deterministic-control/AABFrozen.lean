import AABAverage
open Set Finset MeasureTheory
noncomputable section
namespace OnlineTreeControl

theorem intervalIntegrable_univ_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume a b := by
  have he : (∑ i, f i) = fun t => ∑ i, f i t := by
    funext t
    exact Finset.sum_apply t Finset.univ (fun i => f i)
  rw [← he]
  exact IntervalIntegrable.sum Finset.univ fun i _ => hf i

theorem integral_coordinate {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K}
    (hu : isControl M u) (i : Fin K × Fin K ⊕ Fin K) :
    IntervalIntegrable (fun t => u t i) volume a b :=
  bounded_interval_integrable ((measurable_pi_apply i).comp hu.1)
    (fun t => ⟨(hu.2 t).1 i, (hu.2 t).2 i⟩)

theorem integral_coordinate_sq {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K}
    (hu : isControl M u) (i : Fin K × Fin K ⊕ Fin K) :
    IntervalIntegrable (fun t => (u t i)^2) volume a b :=
  bounded_interval_integrable (((measurable_pi_apply i).comp hu.1).pow_const 2)
    (fun t => ⟨sq_nonneg _, pow_le_pow_left₀ ((hu.2 t).1 i) ((hu.2 t).2 i) _⟩)

theorem frozen_drift_coordinate_exact {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K}
    (hu : isControl M u) (hab : a < b) (z : State K) (k : Fin K) :
    ∫ t in a..b, dynamics z (u t) k = (b-a)*dynamics z (average u a b) k := by
  have h1 (i j : Fin K) : IntervalIntegrable
      (fun t => (pairRate z i j*qOf (u t) i j)*smallJump i j k) volume a b := by
    simpa only [qOf, mul_assoc, mul_comm, mul_left_comm] using
      (integral_coordinate hu (.inl (i,j))).const_mul (pairRate z i j*smallJump i j k)
  have h2 (i : Fin K) : IntervalIntegrable
      (fun t => (giantRate z i*gOf (u t) i)*giantJump i k) volume a b := by
    simpa only [gOf, mul_assoc, mul_comm, mul_left_comm] using
      (integral_coordinate hu (.inr i)).const_mul (giantRate z i*giantJump i k)
  have he (c : ℝ) (i : Fin K × Fin K ⊕ Fin K) :
      ∫ t in a..b, c*u t i = (b-a)*(c*average u a b i) := by
    rw [intervalIntegral.integral_const_mul, average]
    field_simp [(sub_pos.mpr hab).ne']
  unfold dynamics drift
  have hsum1 (i : Fin K) : IntervalIntegrable
      (fun t => ∑ j, pairRate z i j*qOf (u t) i j*smallJump i j k) volume a b := by
    exact intervalIntegrable_univ_sum (fun j => h1 i j)
  rw [intervalIntegral.integral_add
    (by exact intervalIntegrable_univ_sum (fun i => hsum1 i))
    (by exact intervalIntegrable_univ_sum (fun i => h2 i))]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hsum1 i),
    intervalIntegral.integral_finset_sum (fun i _ => h2 i), mul_add, mul_sum, mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => h1 i j), mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [qOf, mul_assoc, mul_comm, mul_left_comm] using he (pairRate z i j*smallJump i j k) (.inl (i,j))
  · apply Finset.sum_congr rfl
    intro i _
    simpa only [gOf, mul_assoc, mul_comm, mul_left_comm] using he (giantRate z i*giantJump i k) (.inr i)

theorem frozen_running_jensen {K : ℕ} {M a b : ℝ} {u : ℝ → Rates K}
    (hu : isControl M u) (hab : a < b) {z : State K} (hz : feasible z) :
    (b-a)*running z (average u a b) ≤ ∫ t in a..b, running z (u t) := by
  have hp (i j : Fin K) : IntervalIntegrable
      (fun t => pairRate z i j*(qOf (u t) i j)^2/2) volume a b :=
    ((integral_coordinate_sq hu (.inl (i,j))).const_mul (pairRate z i j)).div_const 2
  have hg (i : Fin K) : IntervalIntegrable
      (fun t => giantRate z i*(gOf (u t) i)^2/2) volume a b :=
    ((integral_coordinate_sq hu (.inr i)).const_mul (giantRate z i)).div_const 2
  have he (c : ℝ) (hc : 0 ≤ c) (i : Fin K × Fin K ⊕ Fin K) :
      (b-a)*(c*(average u a b i)^2/2) ≤ ∫ t in a..b, c*(u t i)^2/2 := by
    have h := average_square_le (fun t => u t i) ((measurable_pi_apply i).comp hu.1) M a b
      (fun t => ⟨(hu.2 t).1 i,(hu.2 t).2 i⟩) hab
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    unfold average
    linarith only [mul_le_mul_of_nonneg_left h hc]
  unfold running
  have hsum1 (i : Fin K) : IntervalIntegrable
      (fun t => ∑ j, pairRate z i j*(qOf (u t) i j)^2/2) volume a b := by
    exact intervalIntegrable_univ_sum (fun j => hp i j)
  rw [intervalIntegral.integral_add
    (by exact intervalIntegrable_univ_sum (fun i => hsum1 i))
    (by exact intervalIntegrable_univ_sum (fun i => hg i))]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hsum1 i),
    intervalIntegral.integral_finset_sum (fun i _ => hg i), mul_add, mul_sum, mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => hp i j), mul_sum]
    exact Finset.sum_le_sum fun j _ => he _ (pairRate_nonneg hz i j) (.inl (i,j))
  · exact Finset.sum_le_sum fun i _ => he _ (giantRate_nonneg hz i) (.inr i)

#print axioms frozen_drift_coordinate_exact
#print axioms frozen_running_jensen
end OnlineTreeControl
