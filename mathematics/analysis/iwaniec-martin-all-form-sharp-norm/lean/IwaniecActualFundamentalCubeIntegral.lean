import IwaniecActualPeriodizedC1

/-! The true coordinate covering map preserves the product Haar and
fundamental-cube restricted Lebesgue measures. For compact support
strictly inside that cube the literal periodized integral is exactly
the unrestricted Euclidean integral, with no boundary contribution. -/
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d]

def actualFundamentalCube (d : Type*) : Set (d→ℝ) :=
  univ.pi (fun _=>Ioc (-1/2:ℝ) (1/2))

theorem actual_fundamental_cube_measurable : MeasurableSet (actualFundamentalCube d) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _=>measurableSet_Ioc)

theorem actual_torus_fold_preserving_cube :
    MeasurePreserving (actualTorusFold (d:=d)) (volume.restrict (actualFundamentalCube d)) (actualTorusHaar d) := by
  unfold actualFundamentalCube actualTorusHaar
  change MeasurePreserving (actualTorusFold (d:=d))
    ((Measure.pi (fun _ : d=>(volume:Measure ℝ))).restrict (univ.pi (fun _=>Ioc (-1/2:ℝ) (1/2)))) _
  rw [Measure.restrict_pi_pi]
  apply measurePreserving_pi
  intro j
  simpa only [show (-1/2:ℝ)+1=1/2 by norm_num] using UnitAddCircle.measurePreserving_mk (-1/2)

theorem actual_fundamental_cube_integral_eq (F : (d→ℝ)→ℝ) (c : ℝ) (hc : c<1/2)
    (hF : ActualCubeSupport c F) (hC : Continuous F) :
    (∫ q,actualPeriodize F q ∂(actualTorusHaar d))=∫ x,F x := by
  let s := actualFundamentalCube d
  have hm : MeasurableSet s := actual_fundamental_cube_measurable
  have h := actual_torus_fold_preserving_cube (d:=d)
  have hM : StronglyMeasurable (actualPeriodize F) :=
    (actual_periodize_continuous F c hc hF hC).stronglyMeasurable
  have hMap := integral_map_of_stronglyMeasurable (μ:=volume.restrict s) h.measurable hM
  change (∫ q,actualPeriodize F q ∂(Measure.map actualTorusFold (volume.restrict s)))=
    ∫ x,actualPeriodize F (actualTorusFold x) ∂(volume.restrict s) at hMap
  rw [h.map_eq] at hMap
  rw [hMap]
  have he : (∫ x in s,actualPeriodize F (actualTorusFold x))=∫ x in s,F x := by
    apply setIntegral_congr_fun hm
    intro x hx
    apply actual_periodize_closed_cube F c hc hF
    intro j
    exact Ioc_subset_Icc_self (hx j (mem_univ j))
  rw [he,←integral_indicator hm]
  congr 1
  funext x
  by_cases hx : x∈s
  · simp [hx]
  · rw [Set.indicator_of_notMem hx]
    symm
    apply hF
    unfold s actualFundamentalCube at hx
    simp only [Set.mem_pi,Set.mem_univ,forall_const] at hx
    push_neg at hx
    obtain ⟨j,hj⟩ := hx
    refine ⟨j,?_⟩
    rw [mem_Ioc,not_and_or] at hj
    rcases hj with h|h
    · have hj' : x j≤ -1/2 := le_of_not_gt h
      rw [abs_of_nonpos (by linarith only [hj'])]
      linarith
    · have hj' : 1/2<x j := lt_of_not_ge h
      rw [abs_of_nonneg (by linarith only [hj'])]
      linarith

#print axioms IwaniecMartin.actual_torus_fold_preserving_cube
#print axioms IwaniecMartin.actual_fundamental_cube_integral_eq
end IwaniecMartin
