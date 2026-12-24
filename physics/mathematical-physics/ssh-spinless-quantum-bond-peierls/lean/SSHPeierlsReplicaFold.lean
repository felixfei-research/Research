import SSHPeierlsFiniteSpinMoments

noncomputable section
open scoped BigOperators

namespace SSHPeierls

section Replicas
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

def effective (power : ρ → ι → ℕ) (K : ρ → ℝ) (e : ι → Bool) (i : ρ) : ℝ :=
  K i * (1 + monomial (power i) e)

theorem action_pair (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (s e : ι → Bool) :
    action A power K s + action A power K (replica s e) =
      action A power (effective power K e) s := by
  unfold action
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [effective, monomial_replica]
  ring

private def diffKernel (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (u v : ι → ℕ) (s t : ι → Bool) : ℝ :=
  (monomial u s - monomial u t) * (monomial v s - monomial v t) *
    (Real.exp (action A power K s) * Real.exp (action A power K t))

private def replicaFluctuation (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (u v : ι → ℕ) : ℝ :=
  ∑ s : ι → Bool, ∑ t : ι → Bool, diffKernel A power K u v s t

private theorem separate_sum (f g : (ι → Bool) → ℝ) :
    (∑ s : ι → Bool, ∑ t : ι → Bool, f s * g t) =
      (∑ s : ι → Bool, f s) * ∑ t : ι → Bool, g t :=
  (Fintype.sum_mul_sum f g).symm

private theorem replicaFluctuation_eq (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (u v : ι → ℕ) :
    replicaFluctuation A power K u v =
      2 * (moment A power K (u + v) * moment A power K 0 -
        moment A power K u * moment A power K v) := by
  let Z : (ι → Bool) → ℝ := fun s => monomial 0 s * Real.exp (action A power K s)
  let U : (ι → Bool) → ℝ := fun s => monomial u s * Real.exp (action A power K s)
  let V : (ι → Bool) → ℝ := fun s => monomial v s * Real.exp (action A power K s)
  let P : (ι → Bool) → ℝ := fun s => monomial (u + v) s * Real.exp (action A power K s)
  have h (s t : ι → Bool) : diffKernel A power K u v s t =
      P s * Z t + Z s * P t - U s * V t - V s * U t := by
    dsimp only [diffKernel, Z, U, V, P]
    simp only [monomial_zero, one_mul, monomial_add]
    ring
  unfold replicaFluctuation
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [separate_sum]
  change moment A power K (u + v) * moment A power K 0 +
    moment A power K 0 * moment A power K (u + v) -
    moment A power K u * moment A power K v -
    moment A power K v * moment A power K u = _
  ring

private theorem diffKernel_replica (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (u v : ι → ℕ) (s e : ι → Bool) :
    diffKernel A power K u v s (replica s e) =
      ((1 - monomial u e) * (1 - monomial v e)) *
        (monomial (u + v) s * Real.exp (action A power (effective power K e) s)) := by
  unfold diffKernel
  rw [← Real.exp_add, action_pair A power K s e]
  simp only [monomial_replica, monomial_add]
  ring

private theorem replicaFluctuation_nonneg (A : Finset ρ) (power : ρ → ι → ℕ)
    (K : ρ → ℝ) (hK : ∀ a ∈ A, 0 ≤ K a) (u v : ι → ℕ) :
    0 ≤ replicaFluctuation A power K u v := by
  have heq : replicaFluctuation A power K u v =
      ∑ e : ι → Bool, ((1 - monomial u e) * (1 - monomial v e)) *
        moment A power (effective power K e) (u + v) := by
    calc
      replicaFluctuation A power K u v =
          ∑ s : ι → Bool, ∑ e : ι → Bool, diffKernel A power K u v s (replica s e) := by
        unfold replicaFluctuation
        apply Finset.sum_congr rfl
        intro s _
        exact ((replicaEquiv s).sum_comp (diffKernel A power K u v s)).symm
      _ = ∑ e : ι → Bool, ∑ s : ι → Bool, diffKernel A power K u v s (replica s e) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [diffKernel_replica, moment, Finset.mul_sum]
  rw [heq]
  apply Finset.sum_nonneg
  intro e _
  have hKe : ∀ a ∈ A, 0 ≤ effective power K e a := by
    intro a ha
    unfold effective
    exact mul_nonneg (hK a ha) (by linarith only [(monomial_bounds (power a) e).1])
  exact mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (monomial_bounds u e).2)
      (sub_nonneg.mpr (monomial_bounds v e).2)) (griffithsI_raw A power _ hKe _)

/-- Griffiths II in raw moment form; positivity comes from a genuine replica
reindexing and the first inequality for the effective ferromagnetic action. -/
theorem griffithsII_raw (A : Finset ρ) (power : ρ → ι → ℕ)
    (K : ρ → ℝ) (hK : ∀ a ∈ A, 0 ≤ K a) (u v : ι → ℕ) :
    moment A power K u * moment A power K v ≤
      moment A power K (u + v) * moment A power K 0 := by
  have h := replicaFluctuation_nonneg A power K hK u v
  rw [replicaFluctuation_eq] at h
  nlinarith only [h]

end Replicas

section Fold
variable {ι ρ κ : Type*} [Fintype ι] [DecidableEq ι]

def signPolynomial (F : Finset κ) (c : κ → ℝ) (word : κ → ι → ℕ) (s : ι → Bool) : ℝ :=
  ∑ j ∈ F, c j * monomial (word j) s

/-- Literally a finite sampled electronic sign polynomial times the bare oscillator weight. -/
def foldedMoment (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (F : Finset κ) (c : κ → ℝ) (word : κ → ι → ℕ) (u : ι → ℕ) : ℝ :=
  ∑ s : ι → Bool, (monomial u s * Real.exp (action A power K s)) *
    signPolynomial F c word s

theorem foldedMoment_eq (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (F : Finset κ) (c : κ → ℝ) (word : κ → ι → ℕ) (u : ι → ℕ) :
    foldedMoment A power K F c word u = ∑ j ∈ F, c j * moment A power K (u + word j) := by
  calc
    foldedMoment A power K F c word u =
        ∑ s : ι → Bool, ∑ j ∈ F,
          c j * (monomial (u + word j) s * Real.exp (action A power K s)) := by
      unfold foldedMoment signPolynomial
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [monomial_add]
      ring
    _ = ∑ j ∈ F, ∑ s : ι → Bool,
        c j * (monomial (u + word j) s * Real.exp (action A power K s)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.mul_sum _ _ _).symm

theorem foldedMoment_nonneg (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (hK : ∀ a ∈ A, 0 ≤ K a) (F : Finset κ) (c : κ → ℝ) (hc : ∀ j ∈ F, 0 ≤ c j)
    (word : κ → ι → ℕ) (u : ι → ℕ) :
    0 ≤ foldedMoment A power K F c word u := by
  rw [foldedMoment_eq]
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (hc j hj)
    (griffithsI_raw A power K hK (u + word j)))

theorem foldedPartition_pos (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (hK : ∀ a ∈ A, 0 ≤ K a) (F : Finset κ) (c : κ → ℝ) (hc : ∀ j ∈ F, 0 ≤ c j)
    (word : κ → ι → ℕ) (j₀ : κ) (hj₀ : j₀ ∈ F) (hc₀ : 0 < c j₀)
    (hw₀ : word j₀ = 0) :
    0 < foldedMoment A power K F c word 0 := by
  rw [foldedMoment_eq]
  have hpos : 0 < c j₀ * moment A power K (0 + word j₀) := by
    rw [hw₀, zero_add]
    exact mul_pos hc₀ (moment_partition_pos A power K)
  have hle : c j₀ * moment A power K (0 + word j₀) ≤
      ∑ j ∈ F, c j * moment A power K (0 + word j) :=
    Finset.single_le_sum (fun j hj => mul_nonneg (hc j hj)
      (griffithsI_raw A power K hK (0 + word j))) hj₀
  exact hpos.trans_le hle

/-- The paper's insertion inequality is a covariance against the BARE sign law.
There is deliberately no pointwise positivity claim for the unfurled electronic polynomial. -/
theorem foldedInsertion_raw (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ)
    (hK : ∀ a ∈ A, 0 ≤ K a) (F : Finset κ) (c : κ → ℝ) (hc : ∀ j ∈ F, 0 ≤ c j)
    (word : κ → ι → ℕ) (u : ι → ℕ) :
    moment A power K u * foldedMoment A power K F c word 0 ≤
      foldedMoment A power K F c word u * moment A power K 0 := by
  simp only [foldedMoment_eq, zero_add]
  calc
    moment A power K u * (∑ j ∈ F, c j * moment A power K (word j)) =
        ∑ j ∈ F, c j * (moment A power K u * moment A power K (word j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ F, c j * (moment A power K (u + word j) * moment A power K 0) := by
      apply Finset.sum_le_sum
      exact fun j hj => mul_le_mul_of_nonneg_left
        (griffithsII_raw A power K hK u (word j)) (hc j hj)
    _ = (∑ j ∈ F, c j * moment A power K (u + word j)) * moment A power K 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring

end Fold
end SSHPeierls
