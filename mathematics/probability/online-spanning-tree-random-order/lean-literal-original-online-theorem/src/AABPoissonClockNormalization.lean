import AABPoissonOrderedRectangle
open MeasureTheory ProbabilityTheory Set Function Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

def janossyTimeUniform (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 T)

theorem janossyTimeUniform_probability {T : ℝ} (hT : 0<T) :
    IsProbabilityMeasure (janossyTimeUniform T) := by
  refine ⟨?_⟩
  rw [janossyTimeUniform,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul]
  rw [ENNReal.inv_mul_cancel (by simpa using hT) ENNReal.ofReal_ne_top]

theorem janossy_uniform_pi (m : ℕ) {T : ℝ} (hT : 0<T) :
    Measure.pi (fun _ : Fin m => janossyTimeUniform T) =
      ((ENNReal.ofReal T)⁻¹)^m • (volume : Measure (Fin m→ℝ)).restrict
        (Set.univ.pi (fun _ => Ioc 0 T)) := by
  haveI := janossyTimeUniform_probability hT
  rw [volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.pi_pi,smul_eq_mul]
  simp only [janossyTimeUniform,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem janossy_uniform_ordered_clock_measure (k : ℕ) {T : ℝ} (hT : 0<T) :
    (Measure.pi (fun _ : Fin (k+1) => janossyTimeUniform T)).restrict
      {z | StrictMono z} =
        ((ENNReal.ofReal T)⁻¹)^(k+1) • volume.restrict (arrivalTimeSimplex k T) := by
  rw [janossy_uniform_pi _ hT, Measure.restrict_smul]
  have HM : MeasurableSet {z : Fin (k+1)→ℝ | StrictMono z} := by
    have E : {z : Fin (k+1)→ℝ | StrictMono z} =
       ⋂ i : Fin (k+1), ⋂ j : Fin (k+1), if i < j then {z | z i < z j} else Set.univ := by
      ext x; simp only [Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro h i j; split
        · exact h ‹_›
        · exact Set.mem_univ _
      · intro h i j hij
        simpa [hij] using h i j
    rw [E]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
    split
    · exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · exact MeasurableSet.univ
  rw [Measure.restrict_restrict HM]
  have E : ({z : Fin (k+1)→ℝ | StrictMono z} ∩ Set.univ.pi (fun _ => Ioc 0 T)) =
      arrivalTimeSimplex k T := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_univ_pi,arrivalTimeSimplex,Set.mem_Ioc]
    constructor
    · rintro ⟨hs,h⟩
      exact ⟨(h 0).1,hs,(h (Fin.last k)).2⟩
    · rintro ⟨h0,hs,hT⟩
      exact ⟨hs,fun i => ⟨h0.trans_le (hs.monotone (Fin.zero_le i)),
        (hs.monotone (Fin.le_last i)).trans hT⟩⟩
  rw [E]

theorem janossy_clock_and_mark_array {Y : Type} [MeasurableSpace Y]
    (marks : Measure Y) [IsProbabilityMeasure marks] (m : ℕ) {T : ℝ} (hT : 0<T) :
    (Measure.pi (fun _ : Fin m => (janossyTimeUniform T).prod marks)).map
      (fun p => ((fun i => (p i).1),(fun i => (p i).2))) =
        (Measure.pi (fun _ : Fin m => janossyTimeUniform T)).prod
          (Measure.pi (fun _ : Fin m => marks)) := by
  letI := janossyTimeUniform_probability hT
  simpa only [Measure.infinitePi_eq_pi] using
    infinite_configurations_split (fun _ : Fin m => janossyTimeUniform T) (fun _ => marks)

#print axioms janossy_uniform_ordered_clock_measure
#print axioms janossy_clock_and_mark_array
end AABFluid
