import GinibreEdgeMaxMarkProbability

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 3000000

/-- A finite list of Boolean void/occupancy tests, expressed as a measurable event. -/
def edgeVoidSignPattern {Ω J : Type*} (E : J → Set Ω)
    (Z O : Finset J) : Set Ω :=
  {x | (∀ i ∈ Z, x ∈ E i) ∧ (∀ i ∈ O, x ∉ E i)}

lemma edgeVoidSignPattern_measurable {Ω J : Type*} [MeasurableSpace Ω]
    (E : J → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (Z O : Finset J) :
    MeasurableSet (edgeVoidSignPattern E Z O) := by
  have h : edgeVoidSignPattern E Z O =
      (⋂ i ∈ (Z : Set J), E i) ∩ (⋂ i ∈ (O : Set J), (E i)ᶜ) := by
    ext x
    simp [edgeVoidSignPattern]
  rw [h]
  exact (MeasurableSet.biInter Z.countable_toSet (fun i _ => hE i)).inter
    (MeasurableSet.biInter O.countable_toSet (fun i _ => (hE i).compl))

lemma edgeVoidSignPattern_insert {Ω J : Type*} (E : J → Set Ω)
    (Z O : Finset J) (i : J) :
    edgeVoidSignPattern E Z (insert i O) =
      edgeVoidSignPattern E Z O \ edgeVoidSignPattern E (insert i Z) O := by
  ext x
  simp only [edgeVoidSignPattern,Set.mem_setOf_eq,Finset.mem_insert,forall_eq_or_imp,
    Set.mem_diff,not_and]
  tauto

lemma edgeVoidSignPattern_subset_insert {Ω J : Type*} (E : J → Set Ω)
    (Z O : Finset J) (i : J) :
    edgeVoidSignPattern E (insert i Z) O ⊆ edgeVoidSignPattern E Z O := by
  intro x hx
  exact ⟨fun j hj => hx.1 j (Finset.mem_insert_of_mem hj),hx.2⟩

/-- With all finite compound void probabilities known, exact occupancy patterns
converge as real probabilities. The source and target may live on different spaces. -/
theorem edgeVoidSignPattern_tendsto
    {Ω : ℕ → Type*} {Ω' J : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (μ : (n : ℕ) → Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (E : (n : ℕ) → J → Set (Ω n)) (F : J → Set Ω')
    (hE : ∀ n i, MeasurableSet (E n i)) (hF : ∀ i, MeasurableSet (F i))
    (h : ∀ Z : Finset J, Tendsto (fun n => (μ n).real (edgeVoidSignPattern (E n) Z ∅))
      atTop (𝓝 (ν.real (edgeVoidSignPattern F Z ∅)))) (Z O : Finset J) :
    Tendsto (fun n => (μ n).real (edgeVoidSignPattern (E n) Z O))
      atTop (𝓝 (ν.real (edgeVoidSignPattern F Z O))) := by
  induction O using Finset.induction_on generalizing Z with
  | empty => exact h Z
  | @insert i O hi ih =>
    have he (n : ℕ) :
        (μ n).real (edgeVoidSignPattern (E n) Z (insert i O)) =
          (μ n).real (edgeVoidSignPattern (E n) Z O) -
            (μ n).real (edgeVoidSignPattern (E n) (insert i Z) O) := by
      rw [edgeVoidSignPattern_insert]
      exact measureReal_diff (edgeVoidSignPattern_subset_insert _ _ _ _)
        (edgeVoidSignPattern_measurable _ (hE n) _ _)
    have hf : ν.real (edgeVoidSignPattern F Z (insert i O)) =
        ν.real (edgeVoidSignPattern F Z O) - ν.real (edgeVoidSignPattern F (insert i Z) O) := by
      rw [edgeVoidSignPattern_insert]
      exact measureReal_diff (edgeVoidSignPattern_subset_insert _ _ _ _)
        (edgeVoidSignPattern_measurable _ hF _ _)
    simp_rw [he,hf]
    exact (ih Z).sub (ih (insert i Z))

def edgeVoidFeature {Ω J : Type*} (E : J → Set Ω) (x : Ω) : J → Bool :=
  fun i => decide (x ∈ E i)

lemma edgeVoidFeature_pattern {Ω J : Type*} [Fintype J] (E : J → Set Ω)
    (w : J → Bool) :
    {x | edgeVoidFeature E x = w} =
      edgeVoidSignPattern E (Finset.univ.filter (fun i => w i = true))
        (Finset.univ.filter (fun i => w i = false)) := by
  ext x
  simp only [Set.mem_setOf_eq,edgeVoidSignPattern,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hx
    subst w
    exact ⟨fun i h => of_decide_eq_true h,fun i h => of_decide_eq_false h⟩
  · intro hx
    funext i
    cases h : w i
    · exact decide_eq_false (hx.2 i h)
    · exact decide_eq_true (hx.1 i h)

lemma edgeVoidFeature_subset_probability {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : J → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (A : Set (J → Bool)) :
    μ.real {x | edgeVoidFeature E x ∈ A} =
      ∑ w ∈ Finset.univ.filter (fun w => w ∈ A), μ.real {x | edgeVoidFeature E x = w} := by
  let B (w : J → Bool) := {x : Ω | edgeVoidFeature E x = w}
  have hS : {x | edgeVoidFeature E x ∈ A} =
      ⋃ w ∈ (Finset.univ.filter (fun w => w ∈ A) : Finset (J → Bool)), B w := by
    ext x
    simp [B]
  rw [hS]
  apply measureReal_biUnion_finset
  · intro a _ b _ hab
    change Disjoint (B a) (B b)
    rw [Set.disjoint_left]
    intro x ha hb
    exact hab (ha.symm.trans hb)
  · intro w _
    unfold B
    rw [edgeVoidFeature_pattern]
    exact edgeVoidSignPattern_measurable E hE _ _
  · intro w _
    exact measure_ne_top μ _

theorem edgeVoidFeature_tendsto
    {Ω : ℕ → Type*} {Ω' J : Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] [Fintype J]
    (μ : (n : ℕ) → Measure (Ω n)) (ν : Measure Ω')
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (E : (n : ℕ) → J → Set (Ω n)) (F : J → Set Ω')
    (hE : ∀ n i, MeasurableSet (E n i)) (hF : ∀ i, MeasurableSet (F i))
    (h : ∀ Z : Finset J, Tendsto (fun n => (μ n).real (edgeVoidSignPattern (E n) Z ∅))
      atTop (𝓝 (ν.real (edgeVoidSignPattern F Z ∅)))) (A : Set (J → Bool)) :
    Tendsto (fun n => (μ n).real {x | edgeVoidFeature (E n) x ∈ A})
      atTop (𝓝 (ν.real {x | edgeVoidFeature F x ∈ A})) := by
  simp_rw [edgeVoidFeature_subset_probability _ _ (hE _),edgeVoidFeature_subset_probability ν F hF,
    edgeVoidFeature_pattern]
  apply tendsto_finset_sum
  exact fun w _ => edgeVoidSignPattern_tendsto μ ν E F hE hF h _ _

#print axioms edgeVoidSignPattern_tendsto
end
end GinibreWall
