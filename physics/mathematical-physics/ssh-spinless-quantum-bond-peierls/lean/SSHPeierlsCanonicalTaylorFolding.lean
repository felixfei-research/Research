import SSHPeierlsActualMehlerFold
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn

noncomputable section
open scoped BigOperators

namespace SSHPeierls

section Occupation
variable {β : Type*} [Fintype β] [DecidableEq β]

def electronCount (s : β → Bool) : ℕ := (Finset.univ.filter (fun j => s j = true)).card
abbrev Canonical (β : Type*) [Fintype β] (N : ℕ) := {s : β → Bool // electronCount s = N}

/-- The literal canonical untwisted hopping matrix in the ordered occupation
basis: it swaps two different occupations and has no diagonal entry. -/
def canonicalHop (N : ℕ) (j k : β) : Matrix (Canonical β N) (Canonical β N) ℝ := by
  classical
  exact fun s u => if s.1 j ≠ s.1 k ∧ u.1 = (fun i => s.1 (Equiv.swap j k i)) then 1 else 0

theorem canonicalHop_nonneg (N : ℕ) (j k : β) (s u : Canonical β N) :
    0 ≤ canonicalHop N j k s u := by
  classical
  unfold canonicalHop
  split <;> norm_num

theorem canonicalHalf_untwisted (k : ℕ) : (-1 : ℝ) ^ (2*k + 1 - 1) = 1 := by
  have h : 2*k + 1 - 1 = 2*k := by omega
  rw [h, pow_mul]
  norm_num

theorem canonicalFin_nonempty {L N : ℕ} (h : N ≤ L) : Nonempty (Canonical (Fin L) N) := by
  classical
  let occ : Fin L → Bool := fun i => decide (i.val < N)
  let emb : Fin N → Fin L := fun i => ⟨i.val, i.isLt.trans_le h⟩
  have hinj : Function.Injective emb := by
    intro i j eq
    exact Fin.ext (congrArg (fun x : Fin L => x.val) eq)
  have himage : (Finset.univ : Finset (Fin N)).image emb =
      Finset.univ.filter (fun i : Fin L => occ i = true) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    change (∃ j : Fin N, emb j = i) ↔ decide (i.val < N) = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  refine ⟨⟨occ, ?_⟩⟩
  unfold electronCount
  rw [← himage, Finset.card_image_of_injective _ hinj]
  simp

end Occupation

section Coefficients
variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

private def siteExp (i : ι) (n : ℕ) : ι → ℕ := fun j => if j = i then n else 0

private theorem monomial_siteExp (i : ι) (n : ℕ) (s : ι → Bool) :
    monomial (siteExp i n) s = sign (s i) ^ n := by
  unfold monomial
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [siteExp]
  · intro j _ hj
    simp [siteExp, hj]

theorem monomial_sum {γ : Type*} (T : Finset γ) (u : γ → ι → ℕ) (s : ι → Bool) :
    monomial (∑ g ∈ T, u g) s = ∏ g ∈ T, monomial (u g) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert g T hg ih =>
      simp only [Finset.sum_insert hg, Finset.prod_insert hg, monomial_add, ih]

def taylorPower {p d : ℕ} (gate : Fin p → ι) (order : Fin p → Fin (d+1)) : ι → ℕ :=
  ∑ i, siteExp (gate i) (order i).val

theorem taylorPower_monomial {p d : ℕ} (gate : Fin p → ι) (order : Fin p → Fin (d+1))
    (s : ι → Bool) :
    monomial (taylorPower gate order) s = ∏ i, sign (s (gate i)) ^ (order i).val := by
  simp only [taylorPower, monomial_sum, monomial_siteExp]

@[simp] theorem taylorPower_zero {p d : ℕ} (gate : Fin p → ι) :
    taylorPower gate (0 : Fin p → Fin (d+1)) = 0 := by
  ext j
  simp [taylorPower, siteExp]

private theorem matrix_one_nonneg (a b : m) : 0 ≤ (1 : Matrix m m ℝ) a b := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

private theorem matrix_mul_nonneg (U V : Matrix m m ℝ)
    (hU : ∀ a b, 0 ≤ U a b) (hV : ∀ a b, 0 ≤ V a b) (a b : m) :
    0 ≤ (U*V) a b := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (hU a c) (hV c b))

private theorem matrixPower_nonneg (U : Matrix m m ℝ) (hU : ∀ a b, 0 ≤ U a b) :
    ∀ n : ℕ, ∀ a b, 0 ≤ (U^n) a b := by
  intro n
  induction n with
  | zero => simpa only [pow_zero] using matrix_one_nonneg (m := m)
  | succ n ih =>
      intro a b
      rw [pow_succ]
      exact matrix_mul_nonneg _ _ ih hU a b

private theorem matrixList_nonneg (G : List (Matrix m m ℝ))
    (hG : ∀ U ∈ G, ∀ a b, 0 ≤ U a b) : ∀ a b, 0 ≤ G.prod a b := by
  induction G with
  | nil => simpa only [List.prod_nil] using matrix_one_nonneg (m := m)
  | cons U G ih =>
      intro a b
      rw [List.prod_cons]
      exact matrix_mul_nonneg _ _ (hG U (List.mem_cons_self ..))
        (ih fun V hV => hG V (List.mem_cons_of_mem _ hV)) a b

/-- Chronological electronic product of the canonical hopping powers of all gate occurrences. -/
def taylorMatrixWord {p d : ℕ} (B : ι → Matrix m m ℝ) (gate : Fin p → ι)
    (order : Fin p → Fin (d+1)) : Matrix m m ℝ :=
  (List.ofFn (fun j => B (gate j) ^ (order j).val)).prod

def taylorCoefficient {p d : ℕ} (B : ι → Matrix m m ℝ) (gate : Fin p → ι)
    (h : ℝ) (r : ι → ℝ) (order : Fin p → Fin (d+1)) : ℝ :=
  (∏ i, (h * r (gate i)) ^ (order i).val / ((order i).val.factorial : ℝ)) *
    Matrix.trace (taylorMatrixWord B gate order)

theorem taylorCoefficient_nonneg {p d : ℕ} (B : ι → Matrix m m ℝ)
    (hB : ∀ j a b, 0 ≤ B j a b) (gate : Fin p → ι) (h : ℝ) (hh : 0 ≤ h)
    (r : ι → ℝ) (hr : ∀ j, 0 ≤ r j) (order : Fin p → Fin (d+1)) :
    0 ≤ taylorCoefficient B gate h r order := by
  unfold taylorCoefficient
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (pow_nonneg (mul_nonneg hh (hr (gate i))) _) (by positivity)
  · change 0 ≤ ∑ a, taylorMatrixWord B gate order a a
    apply Finset.sum_nonneg
    intro a _
    unfold taylorMatrixWord
    apply matrixList_nonneg
    intro U hU
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hU
    exact matrixPower_nonneg _ (hB (gate j)) _

theorem taylorCoefficient_zero {p d : ℕ} (B : ι → Matrix m m ℝ) (gate : Fin p → ι)
    (h : ℝ) (r : ι → ℝ) :
    taylorCoefficient B gate h r (0 : Fin p → Fin (d+1)) = Fintype.card m := by
  have hW : taylorMatrixWord B gate (0 : Fin p → Fin (d+1)) = 1 := by
    unfold taylorMatrixWord
    apply List.prod_eq_one
    intro U hU
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU
    simp
  rw [taylorCoefficient, hW, Matrix.trace_one]
  simp

end Coefficients

abbrev SSHBasis (k : ℕ) := Canonical (Fin (4*k+2)) (2*k+1)

def sshMatrix (k nt : ℕ) (x : Fin (4*k+2) × ZMod nt) :
    Matrix (SSHBasis k) (SSHBasis k) ℝ :=
  canonicalHop (2*k+1) x.1 (x.1+1)

/-- This is the literal finite Taylor-word cutoff of the inner, bond-by-bond
Trotter word, with the insertion exponent recorded separately. -/
def finiteSSHFold (k nt p d : ℕ) [NeZero nt]
    (M ω h t : ℝ) (r : Fin (4*k+2) × ZMod nt → ℝ) (gate : Fin p → Fin (4*k+2) × ZMod nt)
    (u : Fin (4*k+2) × ZMod nt → ℕ) : ℝ := by
  classical
  exact physicalFold (bondTimeStep (Fin (4*k+2)) nt) M ω h t r
    (Finset.univ : Finset (Fin p → Fin (d+1))) (taylorCoefficient (sshMatrix k nt) gate h r)
    (taylorPower gate) u

theorem finiteSSHFold_partition_pos (k nt p d : ℕ) [NeZero nt]
    (M ω h t : ℝ) (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t)
    (r : Fin (4*k+2) × ZMod nt → ℝ) (hr : ∀ i, 0 ≤ r i)
    (gate : Fin p → Fin (4*k+2) × ZMod nt) :
    0 < finiteSSHFold k nt p d M ω h t r gate 0 := by
  classical
  letI : Nonempty (SSHBasis k) := canonicalFin_nonempty (by omega)
  unfold finiteSSHFold
  refine physicalFold_partition_pos (bondTimeStep (Fin (4*k+2)) nt) M ω h t
    hM hω hh ht r hr Finset.univ _ ?_ (taylorPower gate) (0 : Fin p → Fin (d+1))
    (Finset.mem_univ _) ?_ (taylorPower_zero gate)
  · intro word _
    exact taylorCoefficient_nonneg (sshMatrix k nt)
      (fun j => canonicalHop_nonneg (2*k+1) j.1 (j.1+1)) gate h hh.le r hr word
  · rw [taylorCoefficient_zero]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SSHBasis k))

theorem finiteSSHFold_endpoint_insertion_raw (k nt p d : ℕ) [NeZero nt]
    (M ω h t : ℝ) (hM : 0 < M) (hω : 0 < ω) (hh : 0 < h) (ht : 0 ≤ t)
    (r : Fin (4*k+2) × ZMod nt → ℝ) (hr : ∀ i, 0 ≤ r i)
    (gate : Fin p → Fin (4*k+2) × ZMod nt) (j : Fin (4*k+2) × ZMod nt) :
    let step := bondTimeStep (Fin (4*k+2)) nt
    let K := meshCoupling step (mehlerA M ω h) (mehlerD M ω h) t r
    moment Finset.univ (meshPower step) K (sitePower j) *
        finiteSSHFold k nt p d M ω h t r gate 0 ≤
      finiteSSHFold k nt p d M ω h t r gate (sitePower j) *
        moment Finset.univ (meshPower step) K 0 := by
  classical
  dsimp only
  unfold finiteSSHFold
  refine physicalFold_endpoint_insertion_raw (bondTimeStep (Fin (4*k+2)) nt) M ω h t
    hM hω hh ht r hr Finset.univ _ ?_ (taylorPower gate) j
  intro word _
  exact taylorCoefficient_nonneg (sshMatrix k nt)
    (fun i => canonicalHop_nonneg (2*k+1) i.1 (i.1+1)) gate h hh.le r hr word

end SSHPeierls

#print axioms SSHPeierls.griffithsI_raw
#print axioms SSHPeierls.griffithsII_raw
#print axioms SSHPeierls.mehlerField_rate
#print axioms SSHPeierls.meshMehlerExponent_eq
#print axioms SSHPeierls.canonicalHalf_untwisted
#print axioms SSHPeierls.taylorCoefficient_zero
#print axioms SSHPeierls.finiteSSHFold_partition_pos
#print axioms SSHPeierls.finiteSSHFold_endpoint_insertion_raw
