import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChenDokovic

/-- A rank-one normalized-coefficient Hankel array has a geometric common
qubit coordinate, or is the south-pole vector (supported at index four). -/
theorem hankel_geometric_or_pole {K : Type*} [Field K]
    (c₀ c₁ c₂ c₃ c₄ : K)
    (h02 : c₀*c₂=c₁^2) (h03 : c₀*c₃=c₁*c₂) (h04 : c₀*c₄=c₂^2)
    (h13 : c₁*c₃=c₂^2) (h24 : c₂*c₄=c₃^2) :
    (∃ t : K, c₁=c₀*t ∧ c₂=c₀*t^2 ∧ c₃=c₀*t^3 ∧ c₄=c₀*t^4) ∨
      (c₀=0 ∧ c₁=0 ∧ c₂=0 ∧ c₃=0) := by
  by_cases h : c₀=0
  · right
    rw [h,zero_mul] at h02
    have h1 : c₁=0 := pow_eq_zero (n := 2) (by simpa using h02.symm)
    rw [h1,zero_mul] at h13
    have h2 : c₂=0 := pow_eq_zero (n := 2) (by simpa using h13.symm)
    rw [h2,zero_mul] at h24
    have h3 : c₃=0 := pow_eq_zero (n := 2) (by simpa using h24.symm)
    exact ⟨h,h1,h2,h3⟩
  · left
    let t := c₁/c₀
    have h1 : c₁=c₀*t := by
      dsimp [t]
      rw [mul_comm, div_mul_cancel₀ _ h]
    have h2 : c₂=c₀*t^2 := by
      apply mul_left_cancel₀ h
      rw [h02,h1]
      ring
    have h3 : c₃=c₀*t^3 := by
      apply mul_left_cancel₀ h
      rw [h03,h1,h2]
      ring
    have h4 : c₄=c₀*t^4 := by
      apply mul_left_cancel₀ h
      rw [h04,h2]
      ring
    exact ⟨t,h1,h2,h3,h4⟩

/-- Rank-one product factorization of the 2×4 grouped symmetric coefficients. -/
theorem grouped14_geometric_or_pole {K : Type*} [Field K]
    (c u v : ℕ → K)
    (h : ∀ i j : ℕ, i ≤ 1 → j ≤ 3 → c (i+j)=u i*v j) :
    (∃ t : K, c 1=c 0*t ∧ c 2=c 0*t^2 ∧ c 3=c 0*t^3 ∧ c 4=c 0*t^4) ∨
      (c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3=0) := by
  have m (j k : ℕ) (hj : j ≤ 3) (hk : k ≤ 3) :
      c j*c (1+k)=c k*c (1+j) := by
    have h1 : c j=u 0*v j := by simpa using h 0 j (by omega) hj
    have h2 : c k=u 0*v k := by simpa using h 0 k (by omega) hk
    rw [h1,h2,h 1 k (by omega) hk,h 1 j (by omega) hj]
    ring
  have h02 : c 0*c 2=c 1^2 := by simpa [pow_two] using m 0 1 (by decide) (by decide)
  have h03 : c 0*c 3=c 1*c 2 := by simpa [mul_comm] using m 0 2 (by decide) (by decide)
  have h13 : c 1*c 3=c 2^2 := by simpa [pow_two] using m 1 2 (by decide) (by decide)
  have h04 : c 0*c 4=c 2^2 := by
    have hh : c 0*c 4=c 1*c 3 := by simpa [mul_comm] using m 0 3 (by decide) (by decide)
    exact hh.trans h13
  have h24 : c 2*c 4=c 3^2 := by simpa [pow_two] using m 2 3 (by decide) (by decide)
  exact hankel_geometric_or_pole _ _ _ _ _ h02 h03 h04 h13 h24

/-- Rank-one product factorization of the 3×3 grouped symmetric coefficients. -/
theorem grouped22_geometric_or_pole {K : Type*} [Field K]
    (c u v : ℕ → K)
    (h : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → c (i+j)=u i*v j) :
    (∃ t : K, c 1=c 0*t ∧ c 2=c 0*t^2 ∧ c 3=c 0*t^3 ∧ c 4=c 0*t^4) ∨
      (c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3=0) := by
  have m (i j k l : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) (hl : l ≤ 2) :
      c (i+k)*c (j+l)=c (i+l)*c (j+k) := by
    rw [h i k hi hk,h j l hj hl,h i l hi hl,h j k hj hk]
    ring
  have h02 : c 0*c 2=c 1^2 := by simpa [pow_two] using m 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  have h03 : c 0*c 3=c 1*c 2 := by simpa [mul_comm] using m 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have h13 : c 1*c 3=c 2^2 := by simpa [pow_two] using m 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
  have h04 : c 0*c 4=c 2^2 := by simpa [pow_two] using m 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
  have h24 : c 2*c 4=c 3^2 := by simpa [pow_two] using m 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
  exact hankel_geometric_or_pole _ _ _ _ _ h02 h03 h04 h13 h24

#print axioms hankel_geometric_or_pole
#print axioms grouped14_geometric_or_pole
#print axioms grouped22_geometric_or_pole
end ChenDokovic
