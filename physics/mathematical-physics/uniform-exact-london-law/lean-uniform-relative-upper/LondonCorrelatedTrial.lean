import LondonDyadicRows
import Mathlib.Analysis.InnerProductSpace.LinearMap

open MeasureTheory Set Metric Finset Filter
open scoped ENNReal Topology BigOperators InnerProductSpace
namespace LondonUniform
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I J : Type*}

abbrev Form (H : Type*) [AddCommGroup H] [Module ℝ H] := LinearMap.BilinForm ℝ H

def parityVec [DecidableEq I] (F : Finset I) (P : I → H ≃ₗᵢ[ℝ] H) (x : H) :=
  ∀ i, P i x = if i∈F then -x else x

theorem parity_forces_offdiag_zero [DecidableEq I]
    (P : I → H ≃ₗᵢ[ℝ] H) (M : Form H)
    (hM : ∀ i x y,M (P i x) (P i y)=M x y)
    (F G : Finset I) (hFG : F≠G) {x y : H}
    (hx : parityVec F P x) (hy : parityVec G P y) :
    M x y = 0 := by
  classical
  have hex : ∃ i, ¬(i∈F ↔ i∈G) := by
    by_contra h
    apply hFG
    ext i
    exact not_not.mp (not_exists.mp h i)
  obtain ⟨i,hi⟩ := hex
  have h := hM i x y
  rw [hx i,hy i] at h
  by_cases hiF : i∈F <;> by_cases hiG : i∈G
  · exact False.elim (hi (iff_of_true hiF hiG))
  · simp [hiF,hiG] at h
    linarith
  · simp [hiF,hiG] at h
    linarith
  · exact False.elim (hi (iff_of_false hiF hiG))

theorem symmetric_form_subtract (M : Form H)
    (hSym : ∀ x y,M x y=M y x) (x y : H) :
    M (x-y) (x-y)=M x x-2*M x y+M y y := by
  simp only [map_sub, LinearMap.sub_apply, hSym y x]
  ring

theorem diagonal_summed_form {J : Type*} [DecidableEq J]
    (s : Finset J) (u : J → H) (a : J → ℝ) (M : Form H)
    (hOff : ∀ i∈s,∀ j∈s,i≠j → M (u i) (u j)=0) :
    M (∑ i∈s,a i • u i) (∑ i∈s,a i • u i) =
       ∑ i∈s,(a i)^2*M (u i) (u i) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · ring
  · intro j hj hij
    rw [hOff j hj i hi hij,mul_zero,mul_zero]
  · exact fun h => False.elim (h hi)

theorem cross_interaction_selects_pair {J : Type*} [DecidableEq J]
    (s : Finset J) (u : J → H) (a : J → ℝ) (V : J → Form H) (Φ : H)
    (hSel : ∀ e∈s,∀ f∈s,e≠f → V e Φ (u f)=0) :
    (∑ e∈s,V e) Φ (∑ f∈s,a f • u f) = ∑ e∈s,a e*V e Φ (u e) := by
  simp only [LinearMap.sum_apply,map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro e he
  rw [sum_eq_single e]
  · exact fun f hf hfe => hSel f hf e he hfe
  · exact fun hb => False.elim (hb he)

theorem group_form_correlated_upper {J : Type*} [DecidableEq J]
    (s : Finset J) (u : J → H) (a : J → ℝ) (A : Form H) (V : J → Form H) (Φ : H)
    (hA : ∀ x y,A x y=A y x) (hV : ∀ e ∈ s,∀ x y,V e x y=V e y x)
    (hA₀ : A Φ Φ=0) (hV₀ : ∀ e∈s, V e Φ Φ=0) (hZero : ∀ e∈s,A Φ (u e)=0)
    (hOff : ∀ e∈s,∀ f∈s,e≠f → A (u e) (u f)=0)
    (hSel : ∀ e∈s,∀ f∈s,e≠f → V e Φ (u f)=0)
    (C δ η : ℝ) (hC : 0≤C) (hδ : 0≤δ) (hη : 0≤η)
    (hPair : ∀ e∈s, a e^2*A (u e) (u e) - 2*a e*V e Φ (u e) ≤ -(C-δ)*a e^2)
    (Ξ : H := ∑ e∈s,a e • u e) (hΞ : Ξ=∑ e∈s,a e • u e := by rfl)
    (W : ℝ := ∑ e∈s,a e^2) (hW : W=∑ e∈s,a e^2 := by rfl)
    (hQ : (∑ e∈s,V e) Ξ Ξ ≤ η*W) :
    (A + ∑ e∈s,V e) (Φ-Ξ) (Φ-Ξ) ≤ -(C-δ-η)*W := by
  let M : Form H := A + ∑ e∈s,V e
  have hSym : ∀ x y,M x y=M y x := by
    intro x y
    simp only [M,LinearMap.add_apply,LinearMap.sum_apply,hA x y]
    congr 1
    exact sum_congr rfl fun e he => hV e he x y
  have hM0 : M Φ Φ=0 := by
    simp only [M,LinearMap.add_apply,LinearMap.sum_apply,hA₀,zero_add]
    exact sum_eq_zero hV₀
  have hAZ : A Φ Ξ=0 := by
    rw [hΞ,map_sum]
    apply sum_eq_zero
    intro e he
    simp [hZero e he]
  have hCross := cross_interaction_selects_pair s u a V Φ hSel
  have hDiag := diagonal_summed_form s u a A hOff
  change M (Φ-Ξ) (Φ-Ξ) ≤ _
  rw [symmetric_form_subtract M hSym,hM0]
  have he : M Φ Ξ = ∑ e∈s,a e*V e Φ (u e) := by
    simp only [M,LinearMap.add_apply,hAZ,zero_add]
    rw [hΞ,hCross]
  have hDiagM : M Ξ Ξ =
      (∑ e∈s,a e^2*A (u e) (u e)) + (∑ e∈s,V e) Ξ Ξ := by
    simp only [M,LinearMap.add_apply]
    congr 1
    rw [hΞ,hDiag]
  rw [he,hDiagM]
  have hs := sum_le_sum hPair
  simp_rw [mul_assoc] at hs
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← hW] at hs
  linarith

#print axioms parity_forces_offdiag_zero
#print axioms group_form_correlated_upper
end
end LondonUniform
