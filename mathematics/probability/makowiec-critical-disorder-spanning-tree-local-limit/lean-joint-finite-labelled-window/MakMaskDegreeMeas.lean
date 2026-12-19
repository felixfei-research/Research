import MakMaskedMeas
import MakDegreeCutNetwork
open Set MeasureTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [Countable V] [Countable E]
    [DecidableEq V] [DecidableEq E]

theorem cutoff_incident_card_meas (N : Ω→Network V E) (low : Ω→E→Prop)
    (inc : Ω→V→Finset E)
    (hx : ∀ ω i e,e∈inc ω i ↔ low ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i))
    (hL : ∀e, MeasurableSet {ω | low ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (i : V) : Measurable (fun ω => ((inc ω i).card : ℝ≥0∞)) := by
  classical
  let f (ω : Ω) (e : E) : ℝ≥0∞ := if low ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i) then 1 else 0
  have heq (ω) : (∑' e, f ω e)=((inc ω i).card : ℝ≥0∞) := by
    rw [tsum_eq_sum (s :=inc ω i)]
    · calc
        _ = ∑ _e∈inc ω i, (1:ℝ≥0∞) := sum_congr rfl fun e he => if_pos ((hx ω i e).mp he)
        _ = _ := by simp
    · intro e he; simp [f,←hx,he]
  have hm : Measurable (fun ω => ∑' e, f ω e) := by
    refine Measurable.ennreal_tsum fun e => ?_
    exact Measurable.ite ((hL e).inter ((hH e i).union (hT e i)))
      measurable_const measurable_const
  simpa only [heq] using hm

theorem degree_mask_measurable (N : Ω→Network V E) (low : Ω→E→Prop)
    (inc : Ω→V→Finset E)
    (hx : ∀ ω i e,e∈inc ω i ↔ low ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i))
    (hL : ∀e, MeasurableSet {ω | low ω e})
    (hH : ∀ e i,MeasurableSet {ω | (N ω).head e=i})
    (hT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i})
    (D : ℕ) (e : E) :
    MeasurableSet {ω | degreeKeep (N ω) (low ω) (fun i => (inc ω i).card) D e} := by
  have hg (i : V) : MeasurableSet {ω | (inc ω i).card≤D} := by
    simpa only [Nat.cast_le] using measurableSet_le (cutoff_incident_card_meas N low inc hx hL hH hT i)
      (measurable_const (a := (D : ℝ≥0∞)))
  have hr (f : Ω→V) (hf : ∀ i,MeasurableSet {ω | f ω=i}) :
      MeasurableSet {ω | (inc ω (f ω)).card≤D} := by
    have h : {ω | (inc ω (f ω)).card≤D} = ⋃ i : V, ({ω | f ω=i} ∩ {ω | (inc ω i).card≤D}) := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
      exact ⟨fun hh => ⟨f ω,rfl,hh⟩,fun ⟨i,hi,hh⟩ => hi ▸ hh⟩
    rw [h]
    exact MeasurableSet.iUnion fun i => (hf i).inter (hg i)
  exact (hL e).inter ((hr _ (hH e)).inter (hr _ (hT e)))

end MakWindow
