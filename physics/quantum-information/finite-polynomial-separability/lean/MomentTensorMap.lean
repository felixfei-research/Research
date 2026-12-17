import BlochAtoms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

namespace ChenDokovic
open scoped BigOperators

abbrev BlochPoint := ℝ × ℝ × ℝ
abbrev EntryIndex := Fin 2 × Fin 2
abbrev TensorEntryIndex := Fin 4 → EntryIndex
abbrev MomentWord := Fin 4 → Fin 4

def blochWordLetter (s : Fin 4) (p : BlochPoint) : ℂ :=
  ![1,(p.1 : ℂ),(p.2.1 : ℂ),(p.2.2 : ℂ)] s

def blochEntryCoeff (s : Fin 4) (ij : EntryIndex) : ℂ :=
  if s=0 then (if ij.1=ij.2 then 1 else 0)
  else if s=1 then (if ij.1=ij.2 then 0 else 1)
  else if s=2 then
    (if ij.1=ij.2 then 0 else if ij.1=0 then Complex.I else -Complex.I)
  else (if ij.1=ij.2 then if ij.1=0 then 1 else -1 else 0)

theorem letter_expansion (s : Fin 4) (p : BlochPoint) :
    blochWordLetter s p = ∑ ij : EntryIndex,
      blochEntryCoeff s ij * pauliAtom p.1 p.2.1 p.2.2 ij.1 ij.2 := by
  have h := readBloch_from_entries p.1 p.2.1 p.2.2
  fin_cases s <;> rw [Fintype.sum_prod_type] <;>
    simp [blochWordLetter,blochEntryCoeff,Fin.sum_univ_two]
  · exact h.1.symm
  · exact h.2.1.symm
  · calc
      _ = (-Complex.I)*(pauliAtom p.1 p.2.1 p.2.2 1 0-pauliAtom p.1 p.2.1 p.2.2 0 1) :=
        h.2.2.1.symm
      _ = _ := by ring
  · simpa [sub_eq_add_neg] using h.2.2.2.symm

noncomputable def tensorAtomEntry (j : TensorEntryIndex) (p : BlochPoint) : ℂ :=
  ∏ i : Fin 4, pauliAtom p.1 p.2.1 p.2.2 (j i).1 (j i).2

noncomputable def paddedWord (m : MomentWord) (p : BlochPoint) : ℂ :=
  ∏ i : Fin 4, blochWordLetter (m i) p

noncomputable def tensorWordCoeff (m : MomentWord) (j : TensorEntryIndex) : ℂ :=
  ∏ i : Fin 4, blochEntryCoeff (m i) (j i)

theorem paddedWord_as_linear_combination (m : MomentWord) :
    paddedWord m = ∑ j : TensorEntryIndex, tensorWordCoeff m j • tensorAtomEntry j := by
  funext p
  simp only [paddedWord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensorWordCoeff,tensorAtomEntry]
  simp_rw [letter_expansion]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_mul_distrib]

/-- Explicit injectivity on the padded degree-four word moment coordinates:
entrywise evaluation of the true fourth tensor power determines each such
moment. No spectral or separability premise is used. -/
theorem tensor_entries_determine_word_moments
    (L K : (BlochPoint → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ j : TensorEntryIndex, L (tensorAtomEntry j) = K (tensorAtomEntry j)) :
    ∀ m : MomentWord, L (paddedWord m) = K (paddedWord m) := by
  intro m
  rw [paddedWord_as_linear_combination]
  simp only [map_sum,map_smul,h]

#print axioms paddedWord_as_linear_combination
#print axioms tensor_entries_determine_word_moments
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators

theorem padded_letters_exist (n a b c : ℕ) (h : a+b+c≤n) :
    ∃ m : Fin n → Fin 4, ∀ p : BlochPoint,
      (∏ i : Fin n, blochWordLetter (m i) p) =
        (p.1 : ℂ)^a*(p.2.1 : ℂ)^b*(p.2.2 : ℂ)^c := by
  induction n generalizing a b c with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    exact ⟨Fin.elim0,by simp [ha,hb,hc]⟩
  | succ n ih =>
    by_cases ha : a=0
    · by_cases hb : b=0
      · by_cases hc : c=0
        · exact ⟨fun _ => 0,by simp [blochWordLetter,ha,hb,hc]⟩
        · obtain ⟨m,hm⟩ := ih a b (c-1) (by omega)
          refine ⟨Fin.cons 3 m,fun p => ?_⟩
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ,blochWordLetter] at *
          rw [hm]
          conv_rhs => rw [show c=c-1+1 by omega, pow_succ]
          simp <;> ring
      · obtain ⟨m,hm⟩ := ih a (b-1) c (by omega)
        refine ⟨Fin.cons 2 m,fun p => ?_⟩
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,blochWordLetter] at *
        rw [hm]
        conv_rhs => rw [show b=b-1+1 by omega, pow_succ]
        simp <;> ring
    · obtain ⟨m,hm⟩ := ih (a-1) b c (by omega)
      refine ⟨Fin.cons 1 m,fun p => ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,blochWordLetter] at *
      rw [hm]
      conv_rhs => rw [show a=a-1+1 by omega, pow_succ]
      simp <;> ring

theorem tensor_entries_determine_all_quartic_monomials
    (L K : (BlochPoint → ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ j : TensorEntryIndex, L (tensorAtomEntry j) = K (tensorAtomEntry j))
    (a b c : ℕ) (hc : a+b+c≤4) :
    L (fun p => (p.1 : ℂ)^a*(p.2.1 : ℂ)^b*(p.2.2 : ℂ)^c) =
      K (fun p => (p.1 : ℂ)^a*(p.2.1 : ℂ)^b*(p.2.2 : ℂ)^c) := by
  obtain ⟨m,hm⟩ := padded_letters_exist 4 a b c hc
  have he : paddedWord m = fun p => (p.1 : ℂ)^a*(p.2.1 : ℂ)^b*(p.2.2 : ℂ)^c :=
    funext hm
  rw [← he]
  exact tensor_entries_determine_word_moments L K h m

#print axioms tensor_entries_determine_all_quartic_monomials
end ChenDokovic
