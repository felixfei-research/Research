import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChenDokovic
open Polynomial
open scoped BigOperators

abbrev Vertex := ℝ × ℝ × ℝ

/-- The seven cube vertices other than (1,1,1). -/
def cubeVertex : Fin 7 → Vertex :=
  ![(-1,-1,-1),(-1,-1,1),(-1,1,-1),(-1,1,1),
    (1,-1,-1),(1,-1,1),(1,1,-1)]

private theorem vertex_squares (i : Fin 7) :
    (cubeVertex i).1 ^ 2 = 1 ∧ (cubeVertex i).2.1 ^ 2 = 1 ∧
      (cubeVertex i).2.2 ^ 2 = 1 := by
  fin_cases i <;> norm_num [cubeVertex]

private theorem vertex_injective : Function.Injective cubeVertex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cubeVertex] <;> norm_num at h

private theorem vertex_den_pos (i : Fin 7) : 0 < Real.sqrt 3 + (cubeVertex i).2.2 := by
  have ha : 1 < Real.sqrt (3 : ℝ) := by
    have hh := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hz := (vertex_squares i).2.2
  have hz' : -1 ≤ (cubeVertex i).2.2 := by nlinarith
  linarith

/-- North chart of the actual pure-qubit line defined by each Bloch vertex. -/
noncomputable def qubitChart (i : Fin 7) : ℂ :=
  ⟨(cubeVertex i).1 / (Real.sqrt 3 + (cubeVertex i).2.2),
   (cubeVertex i).2.1 / (Real.sqrt 3 + (cubeVertex i).2.2)⟩

theorem qubitChart_injective : Function.Injective qubitChart := by
  intro i j h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (cubeVertex i).1 / (Real.sqrt 3 + (cubeVertex i).2.2) =
    (cubeVertex j).1 / (Real.sqrt 3 + (cubeVertex j).2.2) at hr
  change (cubeVertex i).2.1 / (Real.sqrt 3 + (cubeVertex i).2.2) =
    (cubeVertex j).2.1 / (Real.sqrt 3 + (cubeVertex j).2.2) at hi
  have hr' := (div_eq_div_iff (vertex_den_pos i).ne' (vertex_den_pos j).ne').mp hr
  have hi' := (div_eq_div_iff (vertex_den_pos i).ne' (vertex_den_pos j).ne').mp hi
  have hsq := congrArg (fun v : ℝ => v^2) hr'
  change ((cubeVertex i).1 * (Real.sqrt 3 + (cubeVertex j).2.2))^2 =
    ((cubeVertex j).1 * (Real.sqrt 3 + (cubeVertex i).2.2))^2 at hsq
  rw [mul_pow,mul_pow,(vertex_squares i).1,(vertex_squares j).1,one_mul,one_mul] at hsq
  have he := (sq_eq_sq₀ (vertex_den_pos j).le (vertex_den_pos i).le).mp hsq
  have hz : (cubeVertex i).2.2 = (cubeVertex j).2.2 := by linarith
  rw [hz] at hr' hi'
  have hx := (mul_right_cancel₀ (vertex_den_pos j).ne') hr'
  have hy := (mul_right_cancel₀ (vertex_den_pos j).ne') hi'
  exact vertex_injective (Prod.ext hx (Prod.ext hy hz))

theorem fourthPowerVandermonde (p : Polynomial ℂ) (hp : p.natDegree ≤ 4)
    (hz : ∀ i : Fin 7, p.eval (qubitChart i) = 0) : p = 0 := by
  classical
  by_contra h
  let A := Finset.univ.image qubitChart
  have hc : A.card = 7 := by simp [A,Finset.card_image_of_injective _ qubitChart_injective]
  have hall : A.val ⊆ p.roots := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show a ∈ A from ha)
    exact (mem_roots h).mpr (hz i)
  have hb := card_le_degree_of_subset_roots hall
  rw [hc] at hb
  omega

/-- Actual positive normalization from P(v)^{⊗4}, then the sevenfold average. -/
noncomputable def gramWeight (i : Fin 7) : ℝ :=
  (((Real.sqrt 3 + (cubeVertex i).2.2) / (2 * Real.sqrt 3)) ^ 4) / 7

noncomputable def gramForm (p : Polynomial ℂ) : ℝ :=
  ∑ i : Fin 7, gramWeight i * Complex.normSq (p.eval (qubitChart i))

theorem sevenVertexGram_pos (p : Polynomial ℂ) (hp : p.natDegree ≤ 4) (hn : p ≠ 0) :
    0 < gramForm p := by
  classical
  have hw (i : Fin 7) : 0 < gramWeight i := by
    have h3 := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)
    exact div_pos (pow_pos (div_pos (vertex_den_pos i) (mul_pos (by norm_num) h3)) _) (by norm_num)
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, p.eval (qubitChart i) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (fourthPowerVandermonde p hp h)
  have hpos := mul_pos (hw i) (Complex.normSq_pos.mpr hi)
  unfold gramForm
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => gramWeight j * Complex.normSq (p.eval (qubitChart j)))
      (fun j _ => mul_nonneg (hw j).le (Complex.normSq_nonneg _)) (Finset.mem_univ i))

#print axioms qubitChart_injective
#print axioms fourthPowerVandermonde
#print axioms sevenVertexGram_pos
end ChenDokovic

namespace ChenDokovic

noncomputable def northMass (i : Fin 7) : ℝ :=
  (Real.sqrt 3 + (cubeVertex i).2.2) / (2 * Real.sqrt 3)

/-- The off-diagonal real and imaginary entries, and the lower diagonal
entry, of the line projector with upper diagonal entry northMass. -/
theorem chart_projects_to_bloch (i : Fin 7) :
    northMass i * (qubitChart i).re = (cubeVertex i).1 / (2 * Real.sqrt 3) ∧
    northMass i * (qubitChart i).im = (cubeVertex i).2.1 / (2 * Real.sqrt 3) ∧
    northMass i * Complex.normSq (qubitChart i) =
      (Real.sqrt 3 - (cubeVertex i).2.2) / (2 * Real.sqrt 3) := by
  have hs0 : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs : Real.sqrt (3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hd := (vertex_den_pos i).ne'
  have hp := vertex_squares i
  constructor
  · change northMass i * ((cubeVertex i).1 / (Real.sqrt 3 + (cubeVertex i).2.2)) = _
    unfold northMass
    field_simp
  constructor
  · change northMass i * ((cubeVertex i).2.1 / (Real.sqrt 3 + (cubeVertex i).2.2)) = _
    unfold northMass
    field_simp
  · rw [Complex.normSq_apply]
    change northMass i *
      (((cubeVertex i).1 / (Real.sqrt 3 + (cubeVertex i).2.2)) *
       ((cubeVertex i).1 / (Real.sqrt 3 + (cubeVertex i).2.2)) +
       ((cubeVertex i).2.1 / (Real.sqrt 3 + (cubeVertex i).2.2)) *
       ((cubeVertex i).2.1 / (Real.sqrt 3 + (cubeVertex i).2.2))) = _
    unfold northMass
    have hdiff : (Real.sqrt 3 - (cubeVertex i).2.2) *
        (Real.sqrt 3 + (cubeVertex i).2.2) = (2 : ℝ) := by
      nlinarith [hp.2.2]
    have hnum : (cubeVertex i).1*(cubeVertex i).1 +
        (cubeVertex i).2.1*(cubeVertex i).2.1 = (2 : ℝ) := by nlinarith [hp.1,hp.2.1]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hnum, ← hdiff]
    field_simp

#print axioms chart_projects_to_bloch
end ChenDokovic
