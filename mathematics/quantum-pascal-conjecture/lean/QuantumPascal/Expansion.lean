import QuantumPascal.Parameters
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two specializations of the quantum Pfaff–Saalschütz rule and their exact alignment. -/

namespace QuantumPascal
open Parameters
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Corollary 4.4 of Gutiérrez–Martínez–Szwej–Wildon, with their shift `b = 0`
and nonnegative shift `c`. Terms below `c` have negative first lower index;
terms above `s+c` exceed the second coefficient top. -/
def ProductRule (B : ℤ → ℤ → R) : Prop :=
  ∀ h p s c : ℤ, 0 ≤ h → 0 ≤ p → 0 ≤ s → 0 ≤ c → 0 ≤ p - c →
    B (h+c) p * B h s =
      ∑ r ∈ Finset.Icc c (s+c), B (p-c) (r-c) * B (s+c) r * B (h+r) (p+s)

def compEntry (B : ℤ → ℤ → R) (a b α β t : ℤ) : R :=
  B ((a+t*β)+(b-t*(α+β))) (b-t*(α+β))

def coeff (B : ℤ → ℤ → R) (b α β L r : ℤ) : R :=
  B (P b α β L) (r-α*(L-2)) * B (Q b α β L) r -
    B (P b α β L+delta α β) (r-α*(L-1)) * B (Q b α β L-delta α β) (r+α)

private theorem sum_shift (l u d : ℤ) (f : ℤ → R) :
    ∑ i ∈ Finset.Icc (l+d) (u+d), f i = ∑ i ∈ Finset.Icc l u, f (i+d) := by
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

private theorem extend_Icc {l u U : ℤ} (hl : 0 ≤ l) (hu : u ≤ U)
    (f : ℤ → R) (vanish : ∀ r, r < l ∨ u < r → f r = 0) :
    ∑ r ∈ Finset.Icc l u, f r = ∑ r ∈ Finset.Icc 0 U, f r := by
  apply Finset.sum_subset
  · intro r hr
    simp only [Finset.mem_Icc] at *
    omega
  · intro r _ hr
    apply vanish
    simp only [Finset.mem_Icc] at hr
    omega

theorem aligned_expansion (B : ℤ → ℤ → R) (prod : ProductRule B)
    (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (a b α β L : ℤ) (ha : 0 ≤ a) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : 2 ≤ L) (hb : (α+β)*L ≤ b) :
    compEntry B a b α β 1 * compEntry B a b α β (L-1) -
      compEntry B a b α β 0 * compEntry B a b α β L =
      ∑ r ∈ Finset.Icc 0 (Q b α β L),
        coeff B b α β L r * B (X a b α L + r) (K b α β L) := by
  let z := b - (α+β)*L
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hbz : (α+β)*L + z = b := by dsimp [z]; ring
  have hp : 0 ≤ P b α β L := by
    rw [← hbz, p_slack]
    have := mul_nonneg hβ (show 0 ≤ L-1 by omega)
    omega
  have hp' : 0 ≤ P b α β L + delta α β := by
    rw [← hbz, p_shift_slack]
    have := mul_nonneg hβ (show 0 ≤ L by omega)
    omega
  have hx := outer_h_nonnegative a α β L z ha hβ (by omega) hz
  have hin := product_inputs_nonnegative α β L z hα hβ hL hz
  rw [hbz] at hx hin
  have hc : 0 ≤ α*(L-2) := mul_nonneg (by omega) (by omega)
  have hco : 0 ≤ α*L := mul_nonneg (by omega) (by omega)
  have hcl : 0 ≤ α*(L-1) := mul_nonneg (by omega) (by omega)
  have inner := prod (X a b α L) (b-(α+β)) (b-(α+β)*(L-1)) (α*(L-2))
      (by omega) hin.1 hin.2.1 hc
      (by have : b-(α+β)-α*(L-2) = P b α β L := by unfold P; ring
          omega)
  have outer := prod (X a b α L-α) b (b-(α+β)*L) (α*L) hx
      (by omega) hin.2.2 hco
      (by rw [← p_shift b α β L]; omega)
  let I := fun r => B (P b α β L) (r-α*(L-2)) * B (Q b α β L) r *
                      B (X a b α L+r) (K b α β L)
  let O := fun r => B (P b α β L+delta α β) (r-α*(L-1)) *
                      B (Q b α β L-delta α β) (r+α) * B (X a b α L+r) (K b α β L)
  have ei : compEntry B a b α β 1 * compEntry B a b α β (L-1) =
      ∑ r ∈ Finset.Icc (α*(L-2)) (Q b α β L), I r := by
    simp_rw [
      show X a b α L + α*(L-2) = (a+β)+(b-(α+β)) by unfold X; ring,
      show X a b α L = (a+(L-1)*β)+(b-(L-1)*(α+β)) by unfold X; ring,
      show b-(α+β)-α*(L-2) = P b α β L by unfold P; ring,
      show b-(α+β)*(L-1)+α*(L-2) = Q b α β L by unfold Q; ring,
      show b-(α+β)+(b-(α+β)*(L-1)) = K b α β L by unfold K; ring,
      show (α+β)*(L-1) = (L-1)*(α+β) by ring] at inner
    simpa only [compEntry, I, one_mul,
      show X a b α L = (a+(L-1)*β)+(b-(L-1)*(α+β)) by unfold X; ring] using inner
  have eo : compEntry B a b α β 0 * compEntry B a b α β L =
      ∑ r ∈ Finset.Icc (α*(L-1)) (Q b α β L-β), O r := by
    have shifted := sum_shift (α*(L-1)) (Q b α β L-β) α
      (fun r => B (b-α*L) (r-α*L) * B (b-(α+β)*L+α*L) r *
            B (X a b α L-α+r) (b+(b-(α+β)*L)))
    rw [show α*(L-1)+α = α*L by ring,
        show Q b α β L-β+α = b-(α+β)*L+α*L by unfold Q; ring] at shifted
    have aligned := outer.trans shifted
    simp only [compEntry, O, zero_mul, add_zero, sub_zero]
    simp_rw [
      show X a b α L-α+α*L = a+b by unfold X; ring,
      show X a b α L-α = (a+L*β)+(b-L*(α+β)) by unfold X; ring,
      show b-α*L = P b α β L+delta α β by rw [p_shift],
      show b-(α+β)*L+α*L = Q b α β L-delta α β by rw [q_shift]; ring,
      show b+(b-(α+β)*L) = K b α β L by unfold K; ring,
      show ∀ r : ℤ, r+α-α*L = r-α*(L-1) by intro r; ring,
      show ∀ r : ℤ, ((a+L*β)+(b-L*(α+β)))+(r+α) = X a b α L+r by intro r; unfold X; ring,
      show (α+β)*L = L*(α+β) by ring] at aligned
    exact aligned
  have hi : ∑ r ∈ Finset.Icc (α*(L-2)) (Q b α β L), I r =
      ∑ r ∈ Finset.Icc 0 (Q b α β L), I r := by
    apply extend_Icc hc le_rfl
    intro r hr
    rcases hr with hr | hr
    · simp [I, zeroB _ _ (Or.inl (by omega : r-α*(L-2) < 0))]
    · simp [I, zeroB _ _ (Or.inr hr)]
  have ho : ∑ r ∈ Finset.Icc (α*(L-1)) (Q b α β L-β), O r =
      ∑ r ∈ Finset.Icc 0 (Q b α β L), O r := by
    apply extend_Icc hcl (by omega)
    intro r hr
    rcases hr with hr | hr
    · simp [O, zeroB _ _ (Or.inl (by omega : r-α*(L-1) < 0))]
    · simp [O, zeroB _ _ (Or.inr (outer_support_cutoff b α β L r hr))]
  rw [ei, eo, hi, ho, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact (sub_mul _ _ _).symm

end QuantumPascal
