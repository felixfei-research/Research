import MakDegreeTailUnbounded
import MakDeletionNoLoops
open Set Filter Finset MeasureTheory
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

noncomputable def lowFiniteStars (N : Network V E) (lo : E→Prop) (S : V→Finset E)
    (hS : ∀ i e,e∈S i ↔ lo e ∧ (N.head e=i ∨ N.tail e=i)) :
    FiniteStars (subNetwork N lo) := by
  classical
  refine ⟨fun i => (S i).subtype lo,?_⟩
  intro i e
  rw [mem_subtype,hS]
  simp only [e.property, true_and]
  exact Iff.rfl

theorem lowFiniteStars_card (N : Network V E) (lo : E→Prop) (S : V→Finset E)
    (hS : ∀ i e,e∈S i ↔ lo e ∧ (N.head e=i ∨ N.tail e=i)) (i : V) :
    ((lowFiniteStars N lo S hS).inc i).card=(S i).card := by
  classical
  change ((S i).subtype lo).card=_
  have hh := Finset.sum_subtype_of_mem (s := S i) (fun _ : E => (1:ℕ))
    (fun e he => ((hS i e).mp he).1)
  simpa using hh

noncomputable def incidentCost (N : Network V E) (p : E→Prop) (o : V) : ℝ≥0∞ := by
  classical
  exact ∑' e, if p e ∧ (N.head e=o ∨ N.tail e=o) then ENNReal.ofReal (N.conductance e) else 0

theorem actual_delete_budget_point (N : Network V E) (lo : E→Prop) (S : V→Finset E)
    (hS : ∀ i e,e∈S i ↔ lo e ∧ (N.head e=i ∨ N.tail e=i))
    (D : ℕ) (o : V) (a : ℝ) (ha : 0≤a) :
    let T := lowFiniteStars N lo S hS
    let P := degreeKeep N lo (fun i => (S i).card) D
    (∑' e : {f // ¬ P f},
      (if N.head e.val=N.tail e.val then 0 else ENNReal.ofReal (a*N.conductance e.val)) *
       endpointShare (N.head e.val) (N.tail e.val) o) ≤
    ENNReal.ofReal a * (incidentCost N (fun e => ¬lo e ∧ N.head e≠N.tail e) o +
      ∑ e∈T.inc o, if D<(T.inc o).card ∨ D<(T.inc (other (subNetwork N lo) o e)).card
        then ENNReal.ofReal ((subNetwork N lo).conductance e) else 0) := by
  classical
  let T := lowFiniteStars N lo S hS
  let P := degreeKeep N lo (fun i => (S i).card) D
  let Q := fun e : E => (if N.head e=N.tail e then 0 else ENNReal.ofReal (a*N.conductance e)) *
       endpointShare (N.head e) (N.tail e) o
  let L := fun e : E => if ¬lo e ∧ N.head e≠N.tail e ∧ (N.head e=o ∨ N.tail e=o)
      then ENNReal.ofReal (N.conductance e) else 0
  let H := fun e : E => if e∈S o ∧ (D<(S o).card ∨ D<(S (other N o e)).card)
      then ENNReal.ofReal (N.conductance e) else 0
  have hL : incidentCost N (fun e => ¬lo e ∧ N.head e≠N.tail e) o = ∑' e,L e := by
    unfold incidentCost
    congr 1
    funext e
    simp [L,and_assoc]
  have hH : (∑ e∈T.inc o, if D<(T.inc o).card ∨ D<(T.inc (other (subNetwork N lo) o e)).card
        then ENNReal.ofReal ((subNetwork N lo).conductance e) else 0) = ∑' e,H e := by
    rw [tsum_eq_sum (s := S o)]
    · let F := fun e : E => if D<(S o).card ∨ D<(S (other N o e)).card
          then ENNReal.ofReal (N.conductance e) else 0
      calc
        _ = ∑ e∈(S o).subtype lo,F e.val := by
          apply sum_congr rfl
          intro e _
          have ho : other (subNetwork N lo) o e=other N o e.val := rfl
          simp only [T,lowFiniteStars_card,ho,F]
          rfl
        _ = ∑ e∈S o,F e := Finset.sum_subtype_of_mem F (fun e he => ((hS o e).mp he).1)
        _ = _ := sum_congr rfl fun e he => by simp [F,H,he]
    · intro e he
      simp [H,he]
  change (∑' e : {f // ¬P f}, Q e.val) ≤ ENNReal.ofReal a * (_ + _)
  rw [hL,hH,←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  rw [show (∑' e : {f // ¬P f}, Q e.val) = ∑' e, ({f | ¬P f} : Set E).indicator Q e from
    tsum_subtype _ Q]
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases hp : ¬P e
  · rw [Set.indicator_of_mem (show e∈{f | ¬P f} from hp)]
    by_cases he : N.head e=N.tail e
    · simp [Q,he]
    · by_cases hinc : N.head e=o ∨ N.tail e=o
      · have heS : endpointShare (N.head e) (N.tail e) o≤1 := by
          unfold endpointShare
          split_ifs <;> simp [ENNReal.inv_two_add_inv_two]
        have hB : ENNReal.ofReal (a*N.conductance e) * endpointShare (N.head e) (N.tail e) o ≤
            ENNReal.ofReal a * ENNReal.ofReal (N.conductance e) := by
          rw [ENNReal.ofReal_mul ha]
          simpa using mul_le_mul_left' heS (ENNReal.ofReal a * ENNReal.ofReal (N.conductance e))
        have hQ := hB
        simp only [Q,he,if_false]
        by_cases hlo : lo e
        · have hBad : D<(S o).card ∨ D<(S (other N o e)).card := by
            have hn : ¬ ((S (N.head e)).card≤D ∧ (S (N.tail e)).card≤D) :=
              fun hd => hp ⟨hlo,hd⟩
            rcases hinc with hh|ht
            · rw [←hh,other,if_pos rfl]
              omega
            · have hn' : N.head e ≠ o := fun hz => he (hz.trans ht.symm)
              rw [other,if_neg hn',←ht]
              omega
          have hm := (hS o e).mpr ⟨hlo,hinc⟩
          simpa [L,H,hlo,hm,hBad] using hQ
        · have hNot : e∉S o := fun h => hlo ((hS o e).mp h).1
          simpa [L,H,hlo,he,hinc,hNot] using hQ
      · have no₁ : o≠N.head e := fun h => hinc (Or.inl h.symm)
        have no₂ : o≠N.tail e := fun h => hinc (Or.inr h.symm)
        simp [Q,he,endpointShare,no₁,no₂]
  · simp [Set.indicator,Set.mem_setOf_eq,hp]

end MakWindow
