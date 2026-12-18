import HessianSpectral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
namespace TruncatedCircumradius
open Set Filter
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def convexSamples (S : Set V) (n : ℕ) : Set V :=
  (fun p : (Fin n → ℝ) × (Fin n → V) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.pi univ (fun _ => S))

theorem isCompact_convexSamples {S : Set V} (hS : IsCompact S) (n : ℕ) :
    IsCompact (convexSamples S n) := by
  apply ((isCompact_stdSimplex (Fin n)).prod (isCompact_univ_pi (fun _ => hS))).image
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

theorem convexHull_eq_bounded_samples (S : Set V) :
    convexHull ℝ S = ⋃ m : Fin (Module.finrank ℝ V + 2), convexSamples S m.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨ι,_,z,w,hz,hi,hw,hs,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := Fintype.equivFin ι
    have hdim := hi.card_le_finrank_succ
    have hf := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    let m : Fin (Module.finrank ℝ V + 2) := ⟨Fintype.card ι,by omega⟩
    apply Set.mem_iUnion.mpr
    refine ⟨m,?_⟩
    change x ∈ convexSamples S (Fintype.card ι)
    refine ⟨(w ∘ e.symm,z ∘ e.symm), ⟨⟨fun i => (hw _).le,?_⟩,?_⟩,?_⟩
    · change (∑ i : Fin (Fintype.card ι), w (e.symm i)) = 1
      rw [e.symm.sum_comp,hs]
    · exact fun i _ => hz ⟨e.symm i,rfl⟩
    · change (∑ i : Fin (Fintype.card ι), w (e.symm i) • z (e.symm i)) = x
      exact (e.symm.sum_comp (fun i => w i • z i)).trans hx'
  · intro hx
    obtain ⟨m,p,hp,rfl⟩ := Set.mem_iUnion.mp hx
    exact (convex_convexHull ℝ S).sum_mem
      (fun i _ => hp.1.1 i) hp.1.2
      (fun i _ => subset_convexHull ℝ S (hp.2 i (mem_univ _)))

theorem compact_convexHull_of_compact {S : Set V} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  rw [convexHull_eq_bounded_samples]
  exact isCompact_iUnion fun m => isCompact_convexSamples hS m.val
end
end TruncatedCircumradius
