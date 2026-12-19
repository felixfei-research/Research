import AABArrivalFiltration
import Mathlib.Probability.Process.Filtration

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem arrivalPast_mono : Monotone (arrivalPast E) := by
  intro t s hts
  apply MeasurableSpace.generateFrom_mono
  rintro _ ⟨V,hV,rfl⟩
  refine ⟨V,fun i => ⟨(hV i).1,?_⟩,rfl⟩
  have hsub : Ioi s ⊆ Ioi t := fun _ h => hts.trans_lt h
  rcases (hV i).2 with h | h
  · exact Or.inl (hsub.trans h)
  · exact Or.inr (h.mono_left hsub)

def genuineFiltration (E : Type*) [Fintype E] :
    Filtration ℝ (inferInstance : MeasurableSpace (E → ℝ)) :=
  ⟨arrivalPast E,arrivalPast_mono,arrivalPast_le⟩

theorem arrivalUnseen_in_past (t : ℝ) (e : E) :
    MeasurableSet[arrivalPast E t] {u | t < u e} := by
  apply MeasurableSpace.measurableSet_generateFrom
  let V : E → Set ℝ := fun i => if i=e then Ioi t else univ
  refine ⟨V,fun i => ?_,?_⟩
  · by_cases hi : i=e
    · simp only [V,hi,if_true]
      exact ⟨measurableSet_Ioi,Or.inl (subset_refl _)⟩
    · simp only [V,hi,if_false]
      exact ⟨MeasurableSet.univ,Or.inl (subset_univ _)⟩
  · ext u
    simp only [mem_setOf_eq,mem_univ_pi]
    constructor
    · intro hu i
      by_cases hi : i=e
      · subst i; simpa [V] using hu
      · simp [V,hi]
    · intro hu
      simpa [V] using hu e

instance genuineArrival_probability (E : Type*) [Fintype E] :
    IsProbabilityMeasure (genuineArrival E) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : E => unitUniform))

theorem actual_interval_arrival_past (e : E) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hs : s ≤ 1) (ht1 : t < 1) (C : Set (E → ℝ)) (hC : MeasurableSet[arrivalPast E t] C) :
    (genuineArrival E).real (C ∩ {u | t < u e ∧ u e ≤ s}) =
      ((s-t)/(1-t)) * (genuineArrival E).real (C ∩ {u | t < u e}) := by
  let m := genuineArrival E
  let tail (a : ℝ) : Set (E → ℝ) := {u | a < u e}
  let middle : Set (E → ℝ) := {u | t < u e ∧ u e ≤ s}
  have hmC : MeasurableSet C := arrivalPast_le t C hC
  have htail (a : ℝ) : MeasurableSet (tail a) := measurableSet_lt measurable_const (measurable_pi_apply e)
  have hmid : Disjoint (C ∩ middle) (C ∩ tail s) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨_,_,hu⟩ ⟨_,hu'⟩
    exact (not_lt_of_ge hu) hu'
  have hu : (C ∩ middle) ∪ (C ∩ tail s) = C ∩ tail t := by
    ext u
    change ((u ∈ C ∧ t < u e ∧ u e ≤ s) ∨ (u ∈ C ∧ s < u e)) ↔
      u ∈ C ∧ t < u e
    constructor
    · rintro (⟨hc,he,_⟩ | ⟨hc,he⟩)
      · exact ⟨hc,he⟩
      · exact ⟨hc,hts.trans_lt he⟩
    · rintro ⟨hc,he⟩
      exact (le_or_gt (u e) s).elim (fun hh => Or.inl ⟨hc,he,hh⟩)
        (fun hh => Or.inr ⟨hc,hh⟩)
  have hsplit : m (C ∩ middle) + m (C ∩ tail s) = m (C ∩ tail t) := by
    rw [← measure_union hmid (hmC.inter (htail s)),hu]
  have hsplit' := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hsplit'
  have hlast := congrArg ENNReal.toReal (actual_natural_past_survival e ht hts ht1 C hC)
  rw [ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs),ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le)] at hlast
  change m.real (C ∩ middle) = ((s-t)/(1-t)) * m.real (C ∩ tail t)
  change m.real (C ∩ middle) + m.real (C ∩ tail s) = m.real (C ∩ tail t) at hsplit'
  change m.real (C ∩ tail s) = (1-s)/(1-t) * m.real (C ∩ tail t) at hlast
  rw [hlast] at hsplit'
  have he : (1-s)/(1-t) + (s-t)/(1-t) = 1 := by
    rw [← add_div]
    have hh : 1 - s + (s - t) = 1-t := by ring
    rw [hh,div_self (sub_ne_zero.mpr ht1.ne')]
  have he' := congrArg (fun x : ℝ => x * m.real (C ∩ tail t)) he
  simp only [add_mul,one_mul] at he'
  linarith only [hsplit',he']

#print axioms actual_interval_arrival_past
end AABFluid
