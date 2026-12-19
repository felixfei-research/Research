import MakExpectedTailBudget
import MakCanonicalInc
open Finset Set Filter MeasureTheory
open scoped ENNReal
namespace MakWindow
variable {Ω V : Type*} [Fintype V] [DecidableEq V]

theorem finite_literal_incident_cost (U : Sym2 V→Ω→ℝ) (b R : ℝ) (v : V) (ω : Ω) :
    let N := completeConductanceNetwork (fun e => U e ω) b
    incidentCost N (fun e => ¬completeLow (fun e => U e ω) R e ∧ N.head e≠N.tail e) v =
      ENNReal.ofReal (completeLongIncident U b R v ω) := by
  classical
  let N := completeConductanceNetwork (fun e => U e ω) b
  let f (e : Sym2 V) : ℝ≥0∞ := if
    (¬completeLow (fun e => U e ω) R e ∧ N.head e≠N.tail e) ∧ (N.head e=v ∨ N.tail e=v)
    then ENNReal.ofReal (N.conductance e) else 0
  dsimp only
  unfold incidentCost
  trans (∑' e,f e)
  · congr 1
    funext e
    dsimp only [f,N]
    split_ifs <;> rfl
  let eStar : {j : V // j≠v} ↪ Sym2 V := ⟨fun w => s(v,w.val),starEdge_injective v⟩
  let star : Finset (Sym2 V) := (Finset.univ : Finset {j : V // j≠v}).map eStar
  rw [tsum_eq_sum (s :=star)]
  · rw [Finset.sum_map]
    unfold completeLongIncident
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply sum_congr rfl
      intro j _
      have hj : joins N v j.val (eStar j) :=
        (complete_joins _ _ _ _ _).mpr rfl
      have hn : N.head (eStar j) ≠ N.tail (eStar j) := by
        rcases hj with h|h
        · exact fun h' => j.property (h.2.symm.trans (h'.symm.trans h.1))
        · exact fun h' => j.property (h.2.symm.trans (h'.trans h.1))
      have hi : N.head (eStar j)=v ∨ N.tail (eStar j)=v := hj.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hC : completeLow (fun e => U e ω) R (eStar j) ↔ U (eStar j) ω ≤ R := by
        change (N.head (eStar j)≠N.tail (eStar j) ∧ U (eStar j) ω≤R) ↔ _
        simp [hn]
      have heq : N.conductance (eStar j) = Real.exp (-b*U s(v,j.val) ω) := rfl
      change f (eStar j) = ENNReal.ofReal ((Ioi R).indicator
        (fun x => Real.exp (-b*x)) (U s(v,j.val) ω))
      unfold f
      rw [hC,heq]
      have heq' : U (eStar j) ω=U s(v,j.val) ω := rfl
      rw [heq']
      simp [hi,hn,Set.indicator,not_le]
      split_ifs <;> simp
    · intro j _
      unfold Set.indicator
      split_ifs <;> positivity
  · intro e he
    apply if_neg
    rintro ⟨⟨_,hd⟩,hh⟩
    rcases hh with hh|hh
    · let j : {j : V // j≠v} := ⟨N.tail e,fun ht => hd (hh.trans ht.symm)⟩
      have he' := (complete_joins _ _ v j.val e).mp (show joins N v j.val e from Or.inl ⟨hh,rfl⟩)
      exact he (mem_map.mpr ⟨j,mem_univ _,he'.symm⟩)
    · let j : {j : V // j≠v} := ⟨N.head e,fun ht => hd (ht.trans hh.symm)⟩
      have he' := (complete_joins _ _ v j.val e).mp (show joins N v j.val e from Or.inr ⟨hh,rfl⟩)
      exact he (mem_map.mpr ⟨j,mem_univ _,he'.symm⟩)
end MakWindow

namespace MakWindow
open Finset
variable {Ω V : Type*} [Fintype V] [DecidableEq V]

theorem finite_literal_degree (U : Sym2 V→Ω→ℝ) (b R : ℝ) (v : V) (ω : Ω) :
    ((completeInc (fun e => U e ω) b R v).card : ℝ)=completeCutDegree U R v ω := by
  classical
  let N := completeConductanceNetwork (fun e => U e ω) b
  let eStar : {j : V // j≠v} ↪ Sym2 V := ⟨fun w => s(v,w.val),starEdge_injective v⟩
  let H : Finset {j : V // j≠v} := univ.filter (fun j => U (eStar j) ω≤R)
  have hm : completeInc (fun e => U e ω) b R v = H.map eStar := by
    ext e
    rw [complete_inc_mem,Finset.mem_map]
    constructor
    · rintro ⟨⟨hn,hl⟩,hh⟩
      change N.head e≠N.tail e at hn
      change N.head e=v ∨ N.tail e=v at hh
      rcases hh with hh|hh
      · let j : {j : V // j≠v} := ⟨N.tail e,fun ht => hn (hh.trans ht.symm)⟩
        have he' := (complete_joins _ _ v j.val e).mp (show joins N v j.val e from Or.inl ⟨hh,rfl⟩)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by change U s(v,j.val) ω≤R; rwa [←he']⟩,he'.symm⟩
      · let j : {j : V // j≠v} := ⟨N.head e,fun ht => hn (ht.trans hh.symm)⟩
        have he' := (complete_joins _ _ v j.val e).mp (show joins N v j.val e from Or.inr ⟨hh,rfl⟩)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,by change U s(v,j.val) ω≤R; rwa [←he']⟩,he'.symm⟩
    · rintro ⟨j,hj,rfl⟩
      have he : joins N v j.val (eStar j) := (complete_joins _ _ _ _ _).mpr rfl
      have hn : N.head (eStar j)≠N.tail (eStar j) := by
        rcases he with h|h
        · exact fun h' => j.property (h.2.symm.trans (h'.symm.trans h.1))
        · exact fun h' => j.property (h.2.symm.trans (h'.trans h.1))
      exact ⟨⟨hn,(mem_filter.mp hj).2⟩,he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
  rw [hm,card_map]
  unfold completeCutDegree cutInd
  change (H.card:ℝ)=∑ w : {j : V // j≠v}, if U (eStar w) ω≤R then 1 else 0
  rw [←sum_filter]
  simp [H]
end MakWindow
