import CDArcDegreeActual

open Polynomial
open scoped BigOperators
noncomputable section
namespace ChenDokovic
local instance : DecidableEq ℝ := Classical.decEq ℝ

def actualArcLeading (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  if clearArc arcDen actualArcNumer p = 0 then 1 else
    (clearArc arcDen actualArcNumer p).trailingCoeff

theorem actualArcLeading_ne (p : MvPolynomial (Fin 2) ℝ) : actualArcLeading p ≠ 0 := by
  classical
  unfold actualArcLeading
  split_ifs with h
  · exact one_ne_zero
  · exact trailingCoeff_nonzero_iff_nonzero.mpr h

theorem actualArcLeading_degree (p : MvPolynomial (Fin 2) ℝ) :
    (actualArcLeading p).natDegree ≤ 4*p.totalDegree := by
  classical
  unfold actualArcLeading
  split_ifs
  · simp
  · exact arcBound_lead (actualArc_clear_bound p)

def actualArcExceptional {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 2) ℝ) : Finset ℝ :=
  Finset.univ.biUnion (fun i => (actualArcLeading (p i)).roots.toFinset)

theorem actualArcExceptional_card {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 2) ℝ) :
    (actualArcExceptional p).card ≤ 4 * ∑ i, (p i).totalDegree := by
  classical
  unfold actualArcExceptional
  apply Finset.card_biUnion_le.trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ =>
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (actualArcLeading_degree (p i)))

theorem actualArcExceptional_nonroot {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 2) ℝ) (u : ℝ) (hu : u ∉ actualArcExceptional p) :
    ∀ i, (actualArcLeading (p i)).eval u ≠ 0 := by
  classical
  intro i h
  apply hu
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ?_⟩
  exact (mem_roots (actualArcLeading_ne (p i))).mpr h

#print axioms actualArcExceptional_card
#print axioms actualArcExceptional_nonroot
end ChenDokovic
