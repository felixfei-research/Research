import GroupedAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace ChenDokovic
open scoped Matrix BigOperators

noncomputable def pauliAtom (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i=0 then
    if j=0 then ⟨(1+z)/2,0⟩ else ⟨x/2,-y/2⟩
  else
    if j=0 then ⟨x/2,y/2⟩ else ⟨(1-z)/2,0⟩

theorem unitVector_pair (a b : ℂ) :
    UnitVector (fun i : Fin 2 => if i=0 then a else b) ↔
      Complex.normSq a+Complex.normSq b=1 := by
  unfold UnitVector
  rw [Fin.sum_univ_two]
  simp

/-- Exact full Bloch sphere atom. The chart singularity at the south pole
is covered, rather than silently restricting the convex hull to a chart. -/
theorem pauliAtom_is_unit_projector (x y z : ℝ) (hs : x^2+y^2+z^2=1) :
    ∃ u : Fin 2 → ℂ, UnitVector u ∧ pauliAtom x y z = rankOne u := by
  have hz0 : -1 ≤ z := by nlinarith [sq_nonneg x,sq_nonneg y]
  by_cases hz : z = -1
  · have hx : x=0 := by rw [hz] at hs; nlinarith [sq_nonneg y]
    have hy : y=0 := by rw [hz,hx] at hs; nlinarith
    refine ⟨fun i => if i=0 then 0 else 1,(unitVector_pair 0 1).mpr (by simp),?_⟩
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauliAtom,rankOne,hx,hy,hz,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> apply Complex.ext <;> rfl
  · let A := Real.sqrt ((1+z)/2)
    let b : ℂ := ⟨x/(2*A),y/(2*A)⟩
    have hp : 0 < (1+z)/2 := by exact div_pos (by linarith [lt_of_le_of_ne hz0 (Ne.symm hz)]) (by norm_num)
    have hA : 0 < A := Real.sqrt_pos.mpr hp
    have hA2 : A^2 = (1+z)/2 := Real.sq_sqrt hp.le
    have hb : Complex.normSq b = (1-z)/2 := by
      change (x/(2*A))*(x/(2*A))+(y/(2*A))*(y/(2*A)) = _
      field_simp
      nlinarith [hA2,hs]
    have hb_re : A*b.re=x/2 := by change A*(x/(2*A))=x/2; field_simp
    have hb_im : A*b.im=y/2 := by change A*(y/(2*A))=y/2; field_simp
    refine ⟨fun i => if i=0 then (A : ℂ) else b,
      (unitVector_pair (A : ℂ) b).mpr (by
        rw [Complex.normSq_ofReal,← pow_two,hA2,hb]; ring),?_⟩
    ext i j <;> fin_cases i <;> fin_cases j
    · have H : (⟨(1+z)/2,0⟩ : ℂ) = (A : ℂ)*(starRingEnd ℂ) (A : ℂ) := by
        rw [Complex.mul_conj,Complex.normSq_ofReal,← pow_two,hA2]
        rfl
      simpa [pauliAtom,rankOne] using H
    · have H : (⟨x/2,-y/2⟩ : ℂ) = (A : ℂ)*(starRingEnd ℂ) b := by
        apply Complex.ext
        · simp [Complex.mul_re,Complex.conj_re,hb_re]
        · simp [Complex.mul_im,Complex.conj_im]
          rw [hb_im]
          ring
      simpa [pauliAtom,rankOne] using H
    · have H : (⟨x/2,y/2⟩ : ℂ) = b*(starRingEnd ℂ) (A : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re,Complex.conj_re,mul_comm,hb_re]
        · simp [Complex.mul_im,Complex.conj_im,mul_comm,hb_im]
      simpa [pauliAtom,rankOne] using H
    · have H : (⟨(1-z)/2,0⟩ : ℂ) = b*(starRingEnd ℂ) b := by
        rw [Complex.mul_conj,hb]
        rfl
      simpa [pauliAtom,rankOne] using H

/-- Pauli coordinate observables are recovered by linear combinations of
matrix entries. Products of these identities recover degree-four moments
from fourth tensor powers. -/
theorem readBloch_from_entries (x y z : ℝ) :
    (pauliAtom x y z 0 0 + pauliAtom x y z 1 1 = 1) ∧
    (pauliAtom x y z 0 1 + pauliAtom x y z 1 0 = (x : ℂ)) ∧
    ((-Complex.I)*(pauliAtom x y z 1 0-pauliAtom x y z 0 1) = (y : ℂ)) ∧
    (pauliAtom x y z 0 0-pauliAtom x y z 1 1 = (z : ℂ)) := by
  repeat' apply And.intro
  all_goals apply Complex.ext <;>
    simp [pauliAtom,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im] <;> ring

#print axioms pauliAtom_is_unit_projector
#print axioms readBloch_from_entries
end ChenDokovic
