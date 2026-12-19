import AABGenuineArrival
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def censored (t : ℝ) (s : Set ℝ) : Prop :=
  MeasurableSet s ∧ (Ioi t ⊆ s ∨ Disjoint (Ioi t) s)

def pastRect (E : Type*) [Fintype E] (t : ℝ) : Set (Set (E → ℝ)) :=
  {S | ∃ V : E → Set ℝ, (∀ i, censored t (V i)) ∧ S = univ.pi V}

def arrivalPast (E : Type*) [Fintype E] (t : ℝ) : MeasurableSpace (E → ℝ) :=
  MeasurableSpace.generateFrom (pastRect E t)

theorem pastRect_pi (t : ℝ) : IsPiSystem (pastRect E t) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ _
  refine ⟨fun i => V i ∩ W i,fun i => ⟨(hV i).1.inter (hW i).1,?_⟩,?_⟩
  · rcases (hV i).2 with h | h
    · rcases (hW i).2 with k | k
      · exact Or.inl (subset_inter h k)
      · exact Or.inr (k.mono_right inter_subset_right)
    · exact Or.inr (h.mono_right inter_subset_left)
  · ext u
    simp only [mem_inter_iff,mem_univ_pi]
    exact forall_and.symm

theorem arrivalPast_le (t : ℝ) : arrivalPast E t ≤ (inferInstance : MeasurableSpace (E → ℝ)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨V,hV,rfl⟩
  exact MeasurableSet.univ_pi fun i => (hV i).1

theorem pastRect_survival (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (ht1 : t < 1)
    (C : Set (E → ℝ)) (hC : C ∈ pastRect E t) :
    genuineArrival E (C ∩ {u | s < u e}) =
      (ENNReal.ofReal (1-s) / ENNReal.ofReal (1-t)) * genuineArrival E (C ∩ {u | t < u e}) := by
  rcases hC with ⟨V,hV,rfl⟩
  rcases (hV e).2 with h | h
  · have he : univ.pi V ∩ {u : E → ℝ | t < u e} = univ.pi (Function.update V e (Ioi t)) := by
      ext u
      simp only [mem_inter_iff,mem_univ_pi,mem_setOf_eq]
      constructor
      · rintro ⟨hu,he⟩ i
        by_cases hi : i=e
        · subst i; simpa using he
        · simpa only [Function.update_of_ne hi] using hu i
      · intro hu
        have hel : t < u e := by simpa using hu e
        refine ⟨fun i => ?_,hel⟩
        by_cases hi : i=e
        · subst i; exact h hel
        · simpa only [Function.update_of_ne hi] using hu i
    have he' : univ.pi V ∩ {u : E → ℝ | s < u e} =
        univ.pi (Function.update V e (Ioi t)) ∩ {u : E → ℝ | s < u e} := by
      rw [← he,inter_assoc]
      have hsub : {u : E → ℝ | s < u e} ⊆ {u | t < u e} := by
        intro u hu
        exact hts.trans_lt hu
      rw [inter_eq_right.mpr hsub]
    rw [he,he']
    exact actual_survival_cylinder_ratio E e _ ht hts ht1 (Function.update_self ..)
  · have hz {a : ℝ} (ha : t ≤ a) : univ.pi V ∩ {u : E → ℝ | a < u e} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro u ⟨hu,hu'⟩
      exact Set.disjoint_left.mp h (ha.trans_lt hu') (mem_univ_pi.mp hu e)
    rw [hz hts,hz le_rfl,measure_empty,mul_zero]

theorem actual_natural_past_survival (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (ht1 : t < 1) (C : Set (E → ℝ)) (hC : MeasurableSet[arrivalPast E t] C) :
    genuineArrival E (C ∩ {u | s < u e}) =
      (ENNReal.ofReal (1-s) / ENNReal.ofReal (1-t)) * genuineArrival E (C ∩ {u | t < u e}) := by
  let m := genuineArrival E
  let S (a : ℝ) : Set (E → ℝ) := {u | a < u e}
  let c := ENNReal.ofReal (1-s) / ENNReal.ofReal (1-t)
  have hS (a : ℝ) : MeasurableSet (S a) := measurableSet_lt measurable_const (measurable_pi_apply e)
  have hs (T : Set (E → ℝ)) (hT : MeasurableSet T) :
      m.restrict (S s) T = m (T ∩ S s) := Measure.restrict_apply hT
  have hr (T : Set (E → ℝ)) (hT : MeasurableSet T) :
      (c • m.restrict (S t)) T = c * m (T ∩ S t) := by rw [Measure.smul_apply,Measure.restrict_apply hT,smul_eq_mul]
  have hμ : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : E => unitUniform))
  letI : IsFiniteMeasure m := hμ
  change m (C ∩ S s) = c * m (C ∩ S t)
  rw [← hs C (arrivalPast_le t C hC),← hr C (arrivalPast_le t C hC)]
  refine ext_on_measurableSpace_of_generate_finite (inferInstance : MeasurableSpace (E → ℝ)) (pastRect E t)
     ?_ (arrivalPast_le t) rfl (pastRect_pi t) ?_ hC
  · intro T hT
    have hTm := arrivalPast_le t T (MeasurableSpace.measurableSet_generateFrom hT)
    rw [hs T hTm,hr T hTm]
    exact pastRect_survival e ht hts ht1 T hT
  · rw [hs univ MeasurableSet.univ,hr univ MeasurableSet.univ]
    exact pastRect_survival e ht hts ht1 univ
      ⟨fun _ => univ,fun _ => ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩,by simp⟩

#print axioms actual_natural_past_survival
end AABFluid
