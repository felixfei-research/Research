import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open Finset MeasureTheory Set
namespace MakWindow
variable {E : Type*} [DecidableEq E]

def includes {Ω : Type*} (marks : Ω → E → Bool) (A : Finset E) (ω : Ω) : Prop :=
  ∀ i∈A, marks ω i=true

def absent {Ω : Type*} (marks : Ω → E → Bool) (A : Finset E) (ω : Ω) : Prop :=
  ∀ i∈A, marks ω i=false

noncomputable def oneIf (p : Prop) : ℝ := by
  classical exact if p then 1 else 0

theorem oneIf_and (p q : Prop) :
    oneIf (p ∧ q) = oneIf p*oneIf q := by
  classical by_cases hp : p <;> by_cases hq : q <;> simp [oneIf,hp,hq]

theorem oneIf_not (p : Prop) : oneIf (¬p)=1-oneIf p := by
  classical by_cases h : p <;> simp [oneIf,h]

theorem including_insertion {Ω : Type*} (marks : Ω → E → Bool) (A : Finset E) (i : E) (ω : Ω) :
    includes marks (insert i A) ω ↔ marks ω i=true ∧ includes marks A ω := by
  simp [includes,forall_mem_insert]

theorem exact_pattern_inclusion_exclusion {Ω : Type*} (marks : Ω → E → Bool) (A B : Finset E) (ω : Ω) :
    oneIf (includes marks A ω ∧ absent marks B ω) =
      ∑ S ∈ B.powerset, (-1:ℝ)^S.card * oneIf (includes marks (A∪S) ω) := by
  classical
  induction B using Finset.induction_on generalizing A with
  | empty => simp [absent]
  | insert i B hi ih =>
    have hs (S : Finset E) (hS : S∈B.powerset) : i∉S :=
      fun h => hi ((mem_powerset.mp hS) h)
    have he : (insert i B).powerset = B.powerset ∪ (B.powerset.image (insert i)) := by
      exact Finset.powerset_insert B i
    rw [he,sum_union]
    · rw [sum_image]
      · have hI : (∑ S ∈ B.powerset, (-1:ℝ)^(insert i S).card * oneIf (includes marks (A∪insert i S) ω)) =
            -(∑ S ∈ B.powerset, (-1:ℝ)^S.card * oneIf (includes marks (insert i A∪S) ω)) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro S hS
          rw [card_insert_of_notMem (hs S hS),pow_succ]
          have hset : A∪insert i S = insert i A∪S := by ext x; simp [or_assoc,or_left_comm,or_comm]
          rw [hset]
          ring
        rw [hI,← ih A,← ih (insert i A)]
        have hleft : (includes marks A ω ∧ absent marks (insert i B) ω) ↔
            (includes marks A ω ∧ absent marks B ω) ∧ ¬marks ω i=true := by
          simp only [absent,Finset.forall_mem_insert]
          cases marks ω i <;> simp <;> tauto
        have hright : (includes marks (insert i A) ω ∧ absent marks B ω) ↔
            (includes marks A ω ∧ absent marks B ω) ∧ marks ω i=true := by
          rw [including_insertion]
          tauto
        rw [propext hleft,propext hright]
        simp only [oneIf_and,oneIf_not]
        ring
      · intro S hS T hT h
        have h' := congrArg (erase · i) h
        simpa [erase_insert,hs S hS,hs T hT] using h'
    · apply Finset.disjoint_left.mpr
      intro S hS h
      obtain ⟨T,hT,hEq⟩ := mem_image.mp h
      exact hs S hS (hEq ▸ mem_insert_self _ _)

theorem measurable_includes [Countable E] {Ω : Type*} [MeasurableSpace Ω] (marks : Ω → E → Bool)
    (hm : ∀ i, Measurable (fun ω => marks ω i)) (A : Finset E) :
    MeasurableSet {ω | includes marks A ω} := by
  unfold includes
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i (measurableSet_singleton true)

theorem measurable_absent [Countable E] {Ω : Type*} [MeasurableSpace Ω] (marks : Ω → E → Bool)
    (hm : ∀ i, Measurable (fun ω => marks ω i)) (A : Finset E) :
    MeasurableSet {ω | absent marks A ω} := by
  unfold absent
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i (measurableSet_singleton false)

theorem indicator_oneIf {Ω : Type*} (A : Set Ω) :
    A.indicator (fun _ => (1:ℝ)) = fun ω => oneIf (ω∈A) := by
  classical
  funext ω
  by_cases h : ω∈A
  · rw [Set.indicator_of_mem h]; simp [oneIf,h]
  · rw [Set.indicator_of_notMem h]; simp [oneIf,h]

end MakWindow
