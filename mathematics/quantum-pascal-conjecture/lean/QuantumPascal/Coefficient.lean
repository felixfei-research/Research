import QuantumPascal.Bases
import QuantumPascal.Parameters

namespace QuantumPascal

open Parameters

variable {R : Type*} [CommRing R]

/-- The four coefficient factors are precisely the four corners of a smaller
rectangle when its outer indices are valid. Outside that domain an outer
factor vanishes, so only a product of positive terms remains. -/
theorem coefficient_descent (B : ℤ → ℤ → R) (pos : R → Prop)
    (zeroB : ∀ n k, k < 0 ∨ n < k → B n k = 0)
    (posB : ∀ n k, pos (B n k)) (pmul : ∀ {x y}, pos x → pos y → pos (x*y))
    (u v : ℕ) (huv : u < v) (b L r : ℤ) (hL : 2 ≤ L)
    (ih : Rectangle B pos (v-u) u) :
    let α : ℤ := v-u
    let β : ℤ := u
    let p := P b α β L
    let q := Q b α β L
    let δ := delta α β
    pos (B p (r-α*(L-2)) * B q r -
        B (p+δ) (r-α*(L-1)) * B (q-δ) (r+α)) := by
  dsimp only
  let α : ℤ := v-u
  let β : ℤ := u
  change pos (B (P b α β L) (r-α*(L-2)) * B (Q b α β L) r -
    B (P b α β L + delta α β) (r-α*(L-1)) * B (Q b α β L-delta α β) (r+α))
  by_cases hfirst : 0 ≤ r-α*(L-1)
  · by_cases hlast : r+α ≤ Q b α β L-delta α β
    · obtain ⟨hleft, hright⟩ := new_endpoint_valid b α β L r hfirst hlast
      have hi := ih (aNew α L r) (bNew b α β L r) L hleft hright hL
      have castStep : ((v-u : ℕ) : ℤ) = α := Int.ofNat_sub huv.le
      unfold difference entry at hi
      rw [castStep] at hi
      change pos (B (gTop b α β L r 1) (gBottom α L r 1) *
        B (gTop b α β L r (L-1)) (gBottom α L r (L-1)) -
        B (gTop b α β L r 0) (gBottom α L r 0) *
        B (gTop b α β L r L) (gBottom α L r L)) at hi
      simpa only [g_top_one, g_top_penultimate, g_top_zero, g_top_last,
        g_bottom_one, g_bottom_penultimate, g_bottom_zero, g_bottom_last] using hi
    · rw [zeroB _ (r+α) (Or.inr (by omega)), mul_zero, sub_zero]
      exact pmul (posB _ _) (posB _ _)
  · rw [zeroB _ (r-α*(L-1)) (Or.inl (by omega)), zero_mul, sub_zero]
    exact pmul (posB _ _) (posB _ _)

end QuantumPascal
