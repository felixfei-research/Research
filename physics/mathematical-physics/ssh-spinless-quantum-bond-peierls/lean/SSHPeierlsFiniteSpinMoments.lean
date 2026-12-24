import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace SSHPeierls

/-- The two physical signs of a sampled oscillator position. -/
def sign : Bool → ℝ
  | false => 1
  | true => -1

def xorBit (a b : Bool) : Bool := if a then !b else b

theorem sign_xorBit (a b : Bool) : sign (xorBit a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, xorBit]

theorem xorBit_self_left (a b : Bool) : xorBit a (xorBit a b) = b := by
  cases a <;> cases b <;> rfl

def replica {ι : Type*} (s e : ι → Bool) : ι → Bool :=
  fun i => xorBit (s i) (e i)

def replicaEquiv {ι : Type*} (s : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun := replica s
  invFun := replica s
  left_inv e := funext (fun i => xorBit_self_left (s i) (e i))
  right_inv e := funext (fun i => xorBit_self_left (s i) (e i))

section Signs
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponents record multiplicity, so colliding insertion times need no separate convention. -/
def monomial (u : ι → ℕ) (s : ι → Bool) : ℝ :=
  ∏ i, sign (s i) ^ u i

def sitePower (i : ι) : ι → ℕ := fun j => if j = i then 1 else 0

@[simp] theorem monomial_zero (s : ι → Bool) : monomial 0 s = 1 := by
  simp [monomial]

theorem monomial_add (u v : ι → ℕ) (s : ι → Bool) :
    monomial (u + v) s = monomial u s * monomial v s := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_replica (u : ι → ℕ) (s e : ι → Bool) :
    monomial u (replica s e) = monomial u s * monomial u e := by
  simp only [monomial, replica, sign_xorBit, mul_pow, Finset.prod_mul_distrib]

theorem monomial_sitePower (i : ι) (s : ι → Bool) :
    monomial (sitePower i) s = sign (s i) := by
  unfold monomial
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [sitePower]
  · intro j _ hj
    simp [sitePower, hj]

private theorem unit_sign_mul {u v : ℝ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    u * v = 1 ∨ u * v = -1 := by
  rcases hu with h | h <;> rcases hv with k | k <;> norm_num [h, k]

private theorem sign_pow_cases (b : Bool) (n : ℕ) :
    sign b ^ n = 1 ∨ sign b ^ n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      apply unit_sign_mul ih
      cases b <;> norm_num [sign]

theorem monomial_cases (u : ι → ℕ) (s : ι → Bool) :
    monomial u s = 1 ∨ monomial u s = -1 := by
  have h (A : Finset ι) :
      (∏ i ∈ A, sign (s i) ^ u i) = 1 ∨ (∏ i ∈ A, sign (s i) ^ u i) = -1 := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
        rw [Finset.prod_insert hi]
        exact unit_sign_mul (sign_pow_cases (s i) (u i)) ih
  exact h Finset.univ

theorem monomial_bounds (u : ι → ℕ) (s : ι → Bool) :
    -1 ≤ monomial u s ∧ monomial u s ≤ 1 := by
  rcases monomial_cases u s with h | h <;> rw [h] <;> norm_num

/-- With zero couplings the spin sum factors coordinatewise, including all repeated powers. -/
theorem bare_monomial_sum_nonneg (u : ι → ℕ) :
    0 ≤ ∑ s : ι → Bool, monomial u s := by
  change 0 ≤ ∑ s : ι → Bool, ∏ i, sign (s i) ^ u i
  rw [← Fintype.prod_sum (fun i (b : Bool) => sign b ^ u i)]
  apply Finset.prod_nonneg
  intro i _
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
    Finset.sum_singleton, sign, one_pow]
  rcases sign_pow_cases true (u i) with h | h
  · change (-1 : ℝ) ^ u i = 1 at h
    rw [h]
    norm_num
  · change (-1 : ℝ) ^ u i = -1 at h
    rw [h]
    norm_num

/-- Positive-coupling finite Ising action, including unary and pair interactions. -/
def action (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ) (s : ι → Bool) : ℝ :=
  ∑ a ∈ A, K a * monomial (power a) s

def moment (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ) (u : ι → ℕ) : ℝ :=
  ∑ s : ι → Bool, monomial u s * Real.exp (action A power K s)

private def expEven (k : ℝ) : ℝ := (Real.exp k + Real.exp (-k)) / 2
private def expOdd (k : ℝ) : ℝ := (Real.exp k - Real.exp (-k)) / 2

private theorem expEven_nonneg (k : ℝ) : 0 ≤ expEven k := by
  unfold expEven
  exact div_nonneg (add_nonneg (Real.exp_pos k).le (Real.exp_pos (-k)).le) (by norm_num)

private theorem expOdd_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ expOdd k := by
  unfold expOdd
  have he : Real.exp (-k) ≤ Real.exp k := Real.exp_le_exp.mpr (by linarith)
  exact div_nonneg (sub_nonneg.mpr he) (by norm_num)

private theorem exp_monomial (k : ℝ) (u : ι → ℕ) (s : ι → Bool) :
    Real.exp (k * monomial u s) = expEven k + expOdd k * monomial u s := by
  rcases monomial_cases u s with h | h
  · rw [h, mul_one]
    unfold expEven expOdd
    ring
  · rw [h, mul_neg_one]
    unfold expEven expOdd
    ring

theorem action_insert [DecidableEq ρ] (A : Finset ρ) (power : ρ → ι → ℕ)
    (K : ρ → ℝ) (s : ι → Bool) {a : ρ} (ha : a ∉ A) :
    action (insert a A) power K s = K a * monomial (power a) s + action A power K s := by
  unfold action
  exact Finset.sum_insert ha

private theorem moment_insert [DecidableEq ρ] (A : Finset ρ) (power : ρ → ι → ℕ)
    (K : ρ → ℝ) (u : ι → ℕ) {a : ρ} (ha : a ∉ A) :
    moment (insert a A) power K u =
      expEven (K a) * moment A power K u + expOdd (K a) * moment A power K (u + power a) := by
  unfold moment
  have h (s : ι → Bool) :
      monomial u s * Real.exp (action (insert a A) power K s) =
        expEven (K a) * (monomial u s * Real.exp (action A power K s)) +
        expOdd (K a) * (monomial (u + power a) s * Real.exp (action A power K s)) := by
    rw [action_insert A power K s ha, Real.exp_add, exp_monomial, monomial_add]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.mul_sum]

/-- Griffiths I proved directly for the finite sign law rather than assumed as an input. -/
theorem griffithsI_raw (A : Finset ρ) (power : ρ → ι → ℕ)
    (K : ρ → ℝ) (hK : ∀ a ∈ A, 0 ≤ K a) (u : ι → ℕ) :
    0 ≤ moment A power K u := by
  classical
  have h (B : Finset ρ) :
      (∀ a ∈ B, 0 ≤ K a) → ∀ v : ι → ℕ, 0 ≤ moment B power K v := by
    induction B using Finset.induction_on with
    | empty =>
        intro _ v
        simpa [moment, action] using bare_monomial_sum_nonneg v
    | insert a B ha ih =>
        intro hB v
        have haK : 0 ≤ K a := hB a (Finset.mem_insert_self a B)
        have hBK : ∀ x ∈ B, 0 ≤ K x := fun x hx => hB x (Finset.mem_insert_of_mem hx)
        rw [moment_insert B power K v ha]
        exact add_nonneg (mul_nonneg (expEven_nonneg _) (ih hBK v))
          (mul_nonneg (expOdd_nonneg haK) (ih hBK _))
  exact h A hK u

theorem moment_partition_pos (A : Finset ρ) (power : ρ → ι → ℕ) (K : ρ → ℝ) :
    0 < moment A power K 0 := by
  unfold moment
  simp_rw [monomial_zero, one_mul]
  exact Finset.sum_pos (fun s _ => Real.exp_pos (action A power K s))
    ⟨fun _ => false, Finset.mem_univ _⟩

end Signs
end SSHPeierls
