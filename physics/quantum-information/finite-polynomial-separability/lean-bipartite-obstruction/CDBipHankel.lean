import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace CDBipartite

def binomialPower (x y : ℂ) (k : ℕ) : ℂ := x^(4-k)*y^k

/-- No nonzero hidden rank-one Hankel branch in dimensions 2×4. -/
theorem hankel_one_three
    (c₀ c₁ c₂ c₃ c₄ : ℂ)
    (h₁ : c₀*c₂=c₁^2) (h₂ : c₀*c₃=c₁*c₂) (h₃ : c₀*c₄=c₁*c₃)
    (h₄ : c₁*c₃=c₂^2) (h₅ : c₂*c₄=c₃^2) :
    ∃ u v d : ℂ, c₀=d*binomialPower u v 0 ∧ c₁=d*binomialPower u v 1 ∧
      c₂=d*binomialPower u v 2 ∧ c₃=d*binomialPower u v 3 ∧ c₄=d*binomialPower u v 4 := by
  by_cases h₀ : c₀=0
  · have h₁z : c₁=0 := by simpa [h₀,pow_two] using h₁.symm
    have h₂z : c₂=0 := by simpa [h₁z,pow_two] using h₄.symm
    have h₃z : c₃=0 := by simpa [h₂z,pow_two] using h₅.symm
    exact ⟨0,1,c₄,by simp [binomialPower,h₀,h₁z,h₂z,h₃z]⟩
  · let v := c₁/c₀
    have hv : c₀*v=c₁ := by dsimp [v]; field_simp
    have hc₂ : c₂=c₀*v^2 := by
      apply mul_left_cancel₀ h₀
      calc
        c₀*c₂ = c₁^2 := h₁
        _ = c₀*(c₀*v^2) := by rw [←hv]; ring
    have hc₃ : c₃=c₀*v^3 := by
      apply mul_left_cancel₀ h₀
      calc
        c₀*c₃ = c₁*c₂ := h₂
        _ = c₀*(c₀*v^3) := by rw [←hv,hc₂]; ring
    have hc₄ : c₄=c₀*v^4 := by
      apply mul_left_cancel₀ h₀
      calc
        c₀*c₄ = c₁*c₃ := h₃
        _ = c₀*(c₀*v^4) := by rw [←hv,hc₃]; ring
    exact ⟨1,v,c₀,by simp [binomialPower,hv,hc₂,hc₃,hc₄]⟩

/-- No nonzero hidden rank-one Hankel branch in dimensions 3×3. -/
theorem hankel_two_two
    (c₀ c₁ c₂ c₃ c₄ : ℂ)
    (h₁ : c₀*c₂=c₁^2) (h₂ : c₀*c₃=c₁*c₂) (h₃ : c₀*c₄=c₂^2)
    (h₄ : c₁*c₃=c₂^2) (h₅ : c₂*c₄=c₃^2) :
    ∃ u v d : ℂ, c₀=d*binomialPower u v 0 ∧ c₁=d*binomialPower u v 1 ∧
      c₂=d*binomialPower u v 2 ∧ c₃=d*binomialPower u v 3 ∧ c₄=d*binomialPower u v 4 :=
  hankel_one_three c₀ c₁ c₂ c₃ c₄ h₁ h₂ (h₃.trans h₄.symm) h₄ h₅

theorem product_hankel_matrix_one_three (a : Fin 2 → ℂ) (b : Fin 4→ℂ)
    (c : Fin 5→ℂ) (h : ∀ i j, a i*b j=c ⟨i.val+j.val,by have hi := i.isLt; have hj := j.isLt; omega⟩) :
    ∃ u v d : ℂ, ∀ k : Fin 5, c k=d*binomialPower u v k.val := by
  have h₀ := h 0 0; have h₁ := h 0 1; have h₂ := h 0 2; have h₃ := h 0 3
  have h₄ := h 1 0; have h₅ := h 1 1; have h₆ := h 1 2; have h₇ := h 1 3
  change a 0*b 0=c 0 at h₀
  change a 0*b 1=c 1 at h₁
  change a 0*b 2=c 2 at h₂
  change a 0*b 3=c 3 at h₃
  change a 1*b 0=c 1 at h₄
  change a 1*b 1=c 2 at h₅
  change a 1*b 2=c 3 at h₆
  change a 1*b 3=c 4 at h₇
  obtain ⟨u,v,d,hu₀,hu₁,hu₂,hu₃,hu₄⟩ := hankel_one_three (c 0) (c 1) (c 2) (c 3) (c 4)
    (by rw [←h₀,←h₅,pow_two]; nth_rw 1 [←h₁]; rw [←h₄]; ring)
    (by rw [←h₀,←h₆,←h₄,←h₂]; ring)
    (by rw [←h₀,←h₇,←h₄,←h₃]; ring)
    (by rw [←h₁,←h₆,pow_two]; nth_rw 1 [←h₂]; rw [←h₅]; ring)
    (by rw [←h₂,←h₇,pow_two]; nth_rw 1 [←h₃]; rw [←h₆]; ring)
  exact ⟨u,v,d,fun k=>by fin_cases k <;> assumption⟩

theorem product_hankel_matrix_two_two (a b : Fin 3→ℂ)
    (c : Fin 5→ℂ) (h : ∀ i j, a i*b j=c ⟨i.val+j.val,by have hi := i.isLt; have hj := j.isLt; omega⟩) :
    ∃ u v d : ℂ, ∀ k : Fin 5, c k=d*binomialPower u v k.val := by
  have h₀ := h 0 0; have h₁ := h 0 1; have h₂ := h 0 2
  have h₃ := h 1 0; have h₄ := h 1 1; have h₅ := h 1 2
  have h₆ := h 2 0; have h₇ := h 2 1; have h₈ := h 2 2
  change a 0*b 0=c 0 at h₀
  change a 0*b 1=c 1 at h₁
  change a 0*b 2=c 2 at h₂
  change a 1*b 0=c 1 at h₃
  change a 1*b 1=c 2 at h₄
  change a 1*b 2=c 3 at h₅
  change a 2*b 0=c 2 at h₆
  change a 2*b 1=c 3 at h₇
  change a 2*b 2=c 4 at h₈
  obtain ⟨u,v,d,hu₀,hu₁,hu₂,hu₃,hu₄⟩ := hankel_two_two (c 0) (c 1) (c 2) (c 3) (c 4)
    (by rw [←h₀,←h₄,pow_two]; nth_rw 1 [←h₁]; rw [←h₃]; ring)
    (by rw [←h₀,←h₅,←h₃,←h₂]; ring)
    (by rw [←h₀,←h₈,pow_two]; nth_rw 1 [←h₂]; rw [←h₆]; ring)
    (by rw [←h₁,←h₅,pow_two]; nth_rw 1 [←h₂]; rw [←h₄]; ring)
    (by rw [←h₄,←h₈,pow_two]; nth_rw 1 [←h₅]; rw [←h₇]; ring)
  exact ⟨u,v,d,fun k=>by fin_cases k <;> assumption⟩

#print axioms product_hankel_matrix_one_three
#print axioms product_hankel_matrix_two_two
end CDBipartite
