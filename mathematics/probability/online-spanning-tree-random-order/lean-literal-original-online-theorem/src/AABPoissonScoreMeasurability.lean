import AABPoissonAdaptiveDrift
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

def markedFirstIndices {X : Type*} [DecidableEq X] (clock : X→ℝ)
    {k : ℕ} (x : Fin k→X) (t : ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => clock (x i)<t ∧ (∀ j : Fin k, j < i → x j ≠ x i))

theorem markedFirstIndices_image {X : Type*} [DecidableEq X] (clock : X→ℝ)
    {k : ℕ} (x : Fin k→X) (t : ℝ) :
    (markedFirstIndices clock x t).image x = strictMarkedHistory clock x t := by
  ext z
  simp only [Finset.mem_image,strictMarkedHistory,markedFirstIndices,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨i,hi.1,hx⟩
  · rintro ⟨i,hi,rfl⟩
    let T := (Finset.univ.filter (fun j : Fin k => x j=x i))
    have hT : T.Nonempty := ⟨i,by simp [T]⟩
    let j := T.min' hT
    have hj : x j=x i := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    refine ⟨j,⟨hj ▸ hi,?_⟩,hj⟩
    intro l hl hl'
    have hlT : l∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl'.trans hj⟩
    exact (not_le_of_gt hl) (Finset.min'_le T l hlT)

theorem markedFirstIndices_inj {X : Type*} [DecidableEq X] (clock : X→ℝ)
    {k : ℕ} (x : Fin k→X) (t : ℝ) :
    Set.InjOn x (markedFirstIndices clock x t : Set (Fin k)) := by
  intro i hi j hj he
  have hI := (Finset.mem_filter.mp (show i ∈ Finset.univ.filter _ from hi)).2.2
  have hJ := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter _ from hj)).2.2
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hJ i h he)
  · exact h
  · exact False.elim (hI j h he.symm)

theorem strictScoreSum_as_first_indices {X : Type*} [DecidableEq X] (clock : X→ℝ)
    (score : X→Finset X→ℝ) {k : ℕ} (x : Fin k→X) (t : ℝ) :
    strictScoreSum clock score (strictMarkedHistory clock x t) =
      ∑ i ∈ markedFirstIndices clock x t,score (x i) (strictMarkedHistory clock x (clock (x i))) := by
  unfold strictScoreSum
  let G (y : X) := score y ((strictMarkedHistory clock x t).filter (fun z => clock z < clock y))
  change (∑ y ∈ strictMarkedHistory clock x t, G y) = _
  rw [← markedFirstIndices_image clock x t,Finset.sum_image (markedFirstIndices_inj clock x t)]
  apply Finset.sum_congr rfl
  intro i hi
  change score (x i) ((strictMarkedHistory clock x t).filter (fun z => clock z<clock (x i))) = _
  have H : clock (x i)<t := (Finset.mem_filter.mp (show i∈Finset.univ.filter _ from hi)).2.1
  rw [strictMarkedHistory_filter_nested clock x H.le]

theorem strictScoreSum_tape_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (clock : X→ℝ) (hc : Measurable clock) (heq : MeasurableSet {p : X×X | p.1=p.2}) (score : X→Finset X→ℝ) (k : ℕ)
    (hm : Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (fun p : ℝ × (Fin k→X) => strictScoreSum clock score (strictMarkedHistory clock p.2 p.1)) := by
  simp_rw [strictScoreSum_as_first_indices,markedFirstIndices,Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  have hpi (j : Fin k) : Measurable (fun p : ℝ × (Fin k→X) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hC : MeasurableSet {p : ℝ × (Fin k→X) |
      clock (p.2 i)<p.1 ∧ (∀ j : Fin k, j < i → p.2 j ≠ p.2 i)} := by
    apply (measurableSet_lt (hc.comp (hpi i)) measurable_fst).inter
    change MeasurableSet {p : ℝ × (Fin k→X) | ∀ j : Fin k, j < i → p.2 j≠p.2 i}
    rw [show {p : ℝ × (Fin k→X) | ∀ j : Fin k, j < i → p.2 j≠p.2 i} =
      ⋂ j : Fin k, {p : ℝ × (Fin k→X) | j < i → p.2 j≠p.2 i} by ext p; simp]
    apply MeasurableSet.iInter
    intro j
    by_cases h : j < i
    · have hne : MeasurableSet {p : ℝ × (Fin k→X) | p.2 j≠p.2 i} :=
        (heq.preimage ((hpi j).prodMk (hpi i))).compl
      simpa only [h,true_implies] using hne
    · simp [h]
  exact (hm.comp ((hpi i).prodMk measurable_snd)).piecewise hC measurable_const

theorem strictScoreCompensator_tape_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [SFinite ν]
    (clock : X→ℝ) (hc : Measurable clock) (heq : MeasurableSet {p : X×X | p.1=p.2}) (score : X→Finset X→ℝ) (k : ℕ)
    (hm : Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (fun p : ℝ × (Fin k→X) =>
      strictScoreCompensator r ν clock score p.1 (strictMarkedHistory clock p.2 p.1)) := by
  let F (p : (ℝ × (Fin k→X)) × X) :=
    if clock p.2 < p.1.1 then score p.2 (strictMarkedHistory clock p.1.2 (clock p.2)) else 0
  have hF : Measurable F := (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).piecewise
    (measurableSet_lt (hc.comp measurable_snd) (measurable_fst.comp measurable_fst)) measurable_const
  have he (p : ℝ × (Fin k→X)) :
      strictScoreCompensator r ν clock score p.1 (strictMarkedHistory clock p.2 p.1)
      = (r:ℝ)*∫ y,F (p,y) ∂ν := by
    unfold strictScoreCompensator
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases hy : clock y < p.1
    · simp [F,hy,strictMarkedHistory_filter_nested clock p.2 hy.le]
    · simp [F,hy]
  simp_rw [he]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

theorem strictScoreCentered_tape_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [SFinite ν]
    (clock : X→ℝ) (hc : Measurable clock) (heq : MeasurableSet {p : X×X | p.1=p.2}) (score : X→Finset X→ℝ) (k : ℕ)
    (hm : Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (fun p : ℝ × (Fin k→X) =>
      strictScoreCentered r ν clock score p.1 (strictMarkedHistory clock p.2 p.1)) :=
  (strictScoreSum_tape_measurable clock hc heq score k hm).sub
    (strictScoreCompensator_tape_measurable r ν clock hc heq score k hm)

theorem poissonMixedScore_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [SFinite ν]
    (clock : X→ℝ) (hc : Measurable clock) (heq : MeasurableSet {p : X×X | p.1=p.2}) (score : X→Finset X→ℝ) (k : ℕ)
    (hm : Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (poissonMixedScore r ν clock score k) :=
  ((strictScoreCentered_tape_measurable r ν clock hc heq score k hm).comp
    ((hc.comp measurable_fst).prodMk measurable_snd)).mul hm

#print axioms poissonMixedScore_measurable
end AABFluid

namespace AABFluid

theorem gridRunningPoissonScore_measurable {X : Type*} [MeasurableSpace X] [DecidableEq X]
    (r : ℝ≥0) (ν : Measure X) [SFinite ν]
    (clock : X→ℝ) (hc : Measurable clock) (heq : MeasurableSet {p : X×X | p.1=p.2})
    (score : X→Finset X→ℝ) {K : ℕ} (τ : Fin K→ℝ) (ε : ℝ) (k : ℕ)
    (hm : Measurable (fun p : X × (Fin k→X) => score p.1 (strictMarkedHistory clock p.2 (clock p.1)))) :
    Measurable (fun p : X×(Fin k→X) => gridRunningPoissonScore r ν clock score τ ε p.1
      (strictMarkedHistory clock p.2 (clock p.1))) := by
  classical
  let S : Set (X×(Fin k→X)) := {p | ∀ i : Fin K, τ i≤clock p.1 →
    ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock p.2 (τ i))‖<ε}
  have hS : MeasurableSet S := by
    have he : S = ⋂ i : Fin K, {p : X×(Fin k→X) | τ i≤clock p.1 →
        ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock p.2 (τ i))‖<ε} := by
      ext p
      simp [S]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    have hA : MeasurableSet {p : X×(Fin k→X) | τ i≤clock p.1} := measurableSet_le (measurable_const (a:=τ i)) (hc.comp (measurable_fst (β:=Fin k→X)))
    have hB : MeasurableSet {p : X×(Fin k→X) |
        ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock p.2 (τ i))‖<ε} := by
      apply measurableSet_lt _ measurable_const
      have HB : Measurable (fun p : X×(Fin k→X) => (τ i,p.2)) := measurable_const.prodMk measurable_snd
      have H := (strictScoreCentered_tape_measurable r ν clock hc heq score k hm).comp HB
      exact H.norm
    rw [show {p : X×(Fin k→X) | τ i ≤ clock p.1 →
        ‖strictScoreCentered r ν clock score (τ i) (strictMarkedHistory clock p.2 (τ i))‖ < ε} =
      {p | τ i≤clock p.1}ᶜ ∪ {p | ‖strictScoreCentered r ν clock score (τ i)
        (strictMarkedHistory clock p.2 (τ i))‖<ε} by ext p; simp [imp_iff_not_or]]
    exact hA.compl.union hB
  have he (p : X×(Fin k→X)) :
      gridRunningPoissonScore r ν clock score τ ε p.1 (strictMarkedHistory clock p.2 (clock p.1)) =
      if p∈S then score p.1 (strictMarkedHistory clock p.2 (clock p.1)) else 0 := by
    unfold gridRunningPoissonScore
    congr 1
    change (∀ i : Fin K, τ i≤clock p.1 → _) = (p∈S)
    apply propext
    constructor <;> intro H i hi
    · rw [← strictMarkedHistory_filter_nested clock p.2 hi]
      exact H i hi
    · rw [strictMarkedHistory_filter_nested clock p.2 hi]
      exact H i hi
  simp_rw [he]
  exact hm.piecewise hS measurable_const

#print axioms gridRunningPoissonScore_measurable
end AABFluid
