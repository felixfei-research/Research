import AABAdaptiveCutUniform
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

def CompleteEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

instance (n : ℕ) : Fintype (CompleteEdge n) := inferInstanceAs (Fintype {p : Fin n × Fin n // p.1 < p.2})

theorem completeEdge_card_le (n : ℕ) : Fintype.card (CompleteEdge n) ≤ n^2 := by
  have h := Fintype.card_le_of_injective
      (fun e : CompleteEdge n => (e.val : Fin n × Fin n)) Subtype.val_injective
  simpa [pow_two] using h

/-- When U=V this is the internal edge set. On disjoint vertex sets it is the edge cut.
Every eligible unordered edge occurs once. -/
def cutEdges {n : ℕ} (U V : Finset (Fin n)) : Finset (CompleteEdge n) :=
  Finset.univ.filter (fun e : CompleteEdge n =>
    (e.val.1 ∈ U ∧ e.val.2 ∈ V) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ U))

theorem cutEdges_card_le (n : ℕ) (U V : Finset (Fin n)) :
    (cutEdges U V).card ≤ n^2 :=
  (Finset.card_le_univ _).trans (completeEdge_card_le n)

theorem actual_complete_graph_unseen_cuts_uniform (n : ℕ) (hn : 0 < n) :
    (genuineMarkedArrival (CompleteEdge n)).real {u |
      ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ U V : Finset (Fin n),
        2*(n:ℝ)*Real.sqrt n+1 ≤
          |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card|} ≤
      2*(4:ℝ)^n*((n:ℝ)^2+1)*Real.exp (-8*n) := by
  let family (p : Finset (Fin n) × Finset (Fin n)) := cutEdges p.1 p.2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcard (p) : ((family p).card : ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast cutEdges_card_le n p.1 p.2
  have H := actual_unseen_adaptive_mesh family (n^2) (pow_pos hn _) ((n:ℝ)^2) (2*(n:ℝ)*Real.sqrt n)
      (sq_pos_of_pos hn') (by positivity) hcard
  have hpow : ((n:ℝ)^2) / (↑(n^2) : ℝ) = 1 := by
    push_cast
    exact div_self (pow_ne_zero 2 hn'.ne')
  have he : -2 * (2 * (n:ℝ) * Real.sqrt n)^2 / (n:ℝ)^2 = -8*n := by
    rw [mul_pow,Real.sq_sqrt hn'.le]
    field_simp
    ring
  have hc : (Fintype.card (Finset (Fin n) × Finset (Fin n)) : ℝ) = (4:ℝ)^n := by
    push_cast [Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    rw [← mul_pow]
    norm_num
  rw [hpow,he,hc] at H
  push_cast at H
  have Hset : {u : OfferSample (CompleteEdge n) |
      ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ c,
        2*(n:ℝ)*Real.sqrt n+1 ≤
          |unseenCount t (family c) u - (1-t)*(family c).card|} =
      {u | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ U V : Finset (Fin n),
        2*(n:ℝ)*Real.sqrt n+1 ≤ |unseenCount t (cutEdges U V) u - (1-t)*(cutEdges U V).card|} := by
    ext u
    constructor
    · rintro ⟨t,ht,⟨U,V⟩,he⟩
      exact ⟨t,ht,U,V,he⟩
    · rintro ⟨t,ht,U,V,he⟩
      exact ⟨t,ht,⟨U,V⟩,he⟩
  rw [← Hset]
  convert H using 1 <;> ring

#print axioms actual_complete_graph_unseen_cuts_uniform
end AABFluid
