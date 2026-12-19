import AABPoissonMarkedPalm
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1100000

abbrev PoissonRectangleSample (X : Type*) := Σ k : ℕ, Fin k → X

theorem poissonRectangleSigma_inclusion_measurable {X : Type*} [MeasurableSpace X] (k : ℕ) :
    Measurable (Sigma.mk (β:=fun k : ℕ => Fin k → X) k) :=
  measurable_iff_le_map.mpr (iInf_le _ k)

def poissonRectangleLaw {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X) :
    Measure (PoissonRectangleSample X) :=
  Measure.sum fun k : ℕ => (poissonPMF r k) •
    (Measure.pi (fun _ : Fin k => ν)).map (Sigma.mk (β:=fun k : ℕ => Fin k → X) k)

theorem poissonRectangleLaw_probability {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (poissonRectangleLaw r ν) := by
  refine ⟨?_⟩
  rw [poissonRectangleLaw,Measure.sum_apply _ MeasurableSet.univ]
  have h (k : ℕ) :
      ((Measure.pi (fun _ : Fin k => ν)).map (Sigma.mk (β:=fun k : ℕ => Fin k → X) k)) Set.univ = 1 := by
    rw [Measure.map_apply (poissonRectangleSigma_inclusion_measurable k) MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ
  simp_rw [Measure.smul_apply,smul_eq_mul,h,mul_one]
  exact (poissonPMF r).tsum_coe

theorem poissonRectangleLaw_expectation {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (F : PoissonRectangleSample X → ℝ) (hm : Measurable F) (hi : Integrable F (poissonRectangleLaw r ν)) :
    (∫ x,F x ∂poissonRectangleLaw r ν) =
      poissonRectangleExpected r ν (fun k x => F ⟨k,x⟩) := by
  unfold poissonRectangleLaw at hi ⊢
  rw [integral_sum_measure hi]
  unfold poissonRectangleExpected
  apply tsum_congr
  intro k
  rw [integral_smul_measure,integral_map (poissonRectangleSigma_inclusion_measurable k).aemeasurable
    hm.aestronglyMeasurable]
  change (ENNReal.ofReal (poissonPMFReal r k)).toReal • _ = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg,smul_eq_mul]

theorem poissonRectangleLaw_count {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] (m : ℕ) :
    poissonRectangleLaw r ν {s | s.1=m} = poissonPMF r m := by
  have hm : MeasurableSet {s : PoissonRectangleSample X | s.1=m} := by
    change @MeasurableSet (PoissonRectangleSample X)
      (⨅ k : ℕ, (inferInstance : MeasurableSpace (Fin k→X)).map (Sigma.mk (β:=fun k : ℕ => Fin k → X) k))
      {s | s.1=m}
    rw [MeasurableSpace.measurableSet_iInf]
    intro k
    change MeasurableSet ((Sigma.mk (β:=fun k : ℕ => Fin k → X) k) ⁻¹' {s | s.1 = m})
    change MeasurableSet {x : Fin k → X | k=m}
    exact MeasurableSet.const _
  rw [poissonRectangleLaw,Measure.sum_apply _ hm]
  have H (k : ℕ) :
      ((Measure.pi (fun _ : Fin k => ν)).map (Sigma.mk (β:=fun k : ℕ => Fin k → X) k)) {s | s.1=m} =
        if k=m then 1 else 0 := by
    rw [Measure.map_apply (poissonRectangleSigma_inclusion_measurable k) hm]
    by_cases h : k=m
    · have he : (Sigma.mk (β:=fun k : ℕ => Fin k→X) k) ⁻¹' {s | s.1 = m} = Set.univ := by ext x; simp [h]
      rw [he,measure_univ,if_pos h]
    · have he : (Sigma.mk (β:=fun k : ℕ => Fin k→X) k) ⁻¹' {s | s.1 = m} = ∅ := by ext x; simp [h]
      rw [he,measure_empty,if_neg h]
  simp_rw [Measure.smul_apply,smul_eq_mul,H,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single m]
  · simp
  · intro k hk; simp [hk]

#print axioms poissonRectangleLaw_probability
#print axioms poissonRectangleLaw_expectation
#print axioms poissonRectangleLaw_count
