import QuantumPascal.Bases

namespace QuantumPascal

variable {R : Type*} [CommRing R]

/-- The diagonal indexed from t = 0, using the globally zero-extended B. -/
def diagonal (B : ℤ → ℤ → R) (n k α β t : ℤ) := B (n-α*t) (k+β*t)

/-- GK Conjecture 2, with j the second inner index (the source uses i plus a gap). -/
def GKStatement (B : ℤ → ℤ → R) (pos : R → Prop) : Prop :=
  ∀ n k α β i j : ℤ, 0 ≤ k → k ≤ n → -1 ≤ α → 0 ≤ β → 1 ≤ i → i ≤ j →
    let f := diagonal B n k α β
    pos (f i * f j - f (i-1) * f (j+1))

/-- The comparison restricted to valid outer terms, as on a finite diagonal. -/
def GKValid (B : ℤ → ℤ → R) (pos : R → Prop) : Prop :=
  ∀ n k α β i j : ℤ, 0 ≤ k → k ≤ n → -1 ≤ α → 0 ≤ β → 1 ≤ i → i ≤ j →
    k+β*(i-1) ≤ n-α*(i-1) → k+β*(j+1) ≤ n-α*(j+1) →
    let f := diagonal B n k α β
    pos (f i * f j - f (i-1) * f (j+1))

theorem zero_extension_iff (B : ℤ → ℤ → R) (pos : R → Prop)
    (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (posB : ∀ n k, pos (B n k)) (pmul : ∀ {x y}, pos x → pos y → pos (x*y)) :
    GKStatement B pos ↔ GKValid B pos := by
  constructor
  · intro h n k α β i j hk hn hα hβ hi hj _ _
    exact h n k α β i j hk hn hα hβ hi hj
  · intro h n k α β i j hk hn hα hβ hi hj
    dsimp only [diagonal]
    by_cases hleft : k+β*(i-1) ≤ n-α*(i-1)
    · by_cases hright : k+β*(j+1) ≤ n-α*(j+1)
      · exact h n k α β i j hk hn hα hβ hi hj hleft hright
      · rw [zeroB _ (k+β*(j+1)) (Or.inr (by omega)), mul_zero, sub_zero]
        exact pmul (posB _ _) (posB _ _)
    · rw [zeroB _ (k+β*(i-1)) (Or.inr (by omega)), zero_mul, sub_zero]
      exact pmul (posB _ _) (posB _ _)

/-- Rebase the valid comparison. The exceptional increasing column is a
one-step column comparison even when the right-side direction is negative. -/
theorem valid_of_rectangles (B : ℤ → ℤ → R) (pos : R → Prop)
    (hc : Columns B pos) (rect : ∀ u v, Rectangle B pos u v) : GKValid B pos := by
  intro n k α β i j hk hn hα hβ hi hj hleft hright
  by_cases hv : 0 ≤ α+β
  · let A := k+β*(i-1)
    let D := n-k-(α+β)*(i-1)
    let L := j-i+2
    have ha : 0 ≤ A := add_nonneg hk (mul_nonneg hβ (by omega))
    have hend : L*(α+β) ≤ D := by dsimp [L,D]; linarith only [hright]
    have hv' : ((α+β).toNat : ℤ) = α+β := Int.toNat_of_nonneg hv
    have hβ' : (β.toNat : ℤ) = β := Int.toNat_of_nonneg hβ
    have result := rect β.toNat (α+β).toNat A D L ha (by rwa [hv']) (by dsimp [L]; omega)
    have e (t : ℤ) : entry B A D β.toNat (α+β).toNat t =
        diagonal B n k α β (i-1+t) := by
      unfold entry diagonal A D
      rw [hv', hβ']
      congr 1 <;> ring
    unfold difference at result
    simp only [e, add_zero, show i-1+1=i by omega, show i-1+(L-1)=j by dsimp [L]; omega,
      show i-1+L=j+1 by dsimp [L]; omega] at result
    exact result
  · obtain ⟨rfl, rfl⟩ : α = -1 ∧ β = 0 := by omega
    have h := hc k (n-k+(i-1)) (n-k+(j+1)) hk (by omega) (by omega)
    dsimp [diagonal]
    convert h using 1; ring_nf

end QuantumPascal
