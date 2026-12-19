import GinibreEdgeMaxMarkCompact

open MeasureTheory Filter Set
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3500000

abbrev EdgeConfig (n : ℕ) := Fin (n+1) → ℝ × ℝ

def edgeChartDensity (n : ℕ) (a : ℝ) (x : EdgeConfig n) : ℝ :=
  dens (bulkN n) (fun i => bulkPhysicalPoint n (Real.sqrt 2) a (x i))

lemma edgeChartDensity_nonneg (n : ℕ) (a : ℝ) (x : EdgeConfig n) :
    0 ≤ edgeChartDensity n a x := by unfold edgeChartDensity dens; positivity

lemma edgeChartDensity_measurable (n : ℕ) (a : ℝ) : Measurable (edgeChartDensity n a) := by
  unfold edgeChartDensity dens Matrix.vandermonde
  have hm (i : Fin (n+1)) :
      Continuous (fun x : EdgeConfig n => bulkPhysicalPoint n (Real.sqrt 2) a (x i)) := by
    unfold bulkPhysicalPoint bulkChart
    fun_prop
  exact ((Continuous.norm (continuous_id.matrix_det.comp
    (continuous_matrix (fun i j => (hm i).pow j.val)))).pow 2).measurable.mul
    (Finset.measurable_prod _ (fun i _ => (continuous_const.mul ((hm i).norm.pow 2)).rexp.measurable))

def edgeChartZ (n : ℕ) (a : ℝ) : ℝ :=
  ∫ x, edgeChartDensity n a x ∂bulkPhysicalMu (n+1)

lemma edgeChartZ_ne_zero (n : ℕ) (a : ℝ) : edgeChartZ n a ≠ 0 := by
  have h := edgeOriginalChart_normalized n a
  unfold edgeOriginalChartExpectation bulkOriginalChartExpectation at h
  simp only [Function.comp_def,one_mul] at h
  change ((∫ x, (edgeChartDensity n a x:ℂ) ∂bulkPhysicalMu (n+1))) /
    (∫ x, (edgeChartDensity n a x:ℂ) ∂bulkPhysicalMu (n+1)) = 1 at h
  rw [integral_complex_ofReal] at h
  intro hz
  have hzero : (∫ x, edgeChartDensity n a x ∂bulkPhysicalMu (n+1)) = 0 := hz
  simp [hzero] at h

lemma edgeChartZ_pos (n : ℕ) (a : ℝ) : 0 < edgeChartZ n a :=
  lt_of_le_of_ne (integral_nonneg (edgeChartDensity_nonneg n a)) (Ne.symm (edgeChartZ_ne_zero n a))

lemma edgeChartDensity_integrable (n : ℕ) (a : ℝ) :
    Integrable (edgeChartDensity n a) (bulkPhysicalMu (n+1)) := by
  by_contra h
  exact edgeChartZ_ne_zero n a (integral_undef h)

def edgeChartProbability (n : ℕ) (a : ℝ) : Measure (EdgeConfig n) :=
  (ENNReal.ofReal (edgeChartZ n a))⁻¹ •
     (bulkPhysicalMu (n+1)).withDensity (fun x => ENNReal.ofReal (edgeChartDensity n a x))

instance edgeChart_isProbability (n : ℕ) (a : ℝ) : IsProbabilityMeasure (edgeChartProbability n a) := by
  constructor
  unfold edgeChartProbability
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (edgeChartDensity_integrable n a)
      (Eventually.of_forall (edgeChartDensity_nonneg n a)),smul_eq_mul]
  change (ENNReal.ofReal (edgeChartZ n a))⁻¹ * ENNReal.ofReal (edgeChartZ n a) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (edgeChartZ_pos n a)).ne' ENNReal.ofReal_ne_top

lemma edgeChart_event_real (n : ℕ) (a : ℝ) (A : Set (EdgeConfig n)) (hA : MeasurableSet A) :
    (edgeChartProbability n a).real A =
      (∫ x in A, edgeChartDensity n a x ∂bulkPhysicalMu (n+1))/(edgeChartZ n a) := by
  unfold edgeChartProbability Measure.real
  rw [Measure.smul_apply,withDensity_apply _ hA,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (edgeChartZ_pos n a).le,
    ←ofReal_integral_eq_lintegral_ofReal (edgeChartDensity_integrable n a).integrableOn
      (Eventually.of_forall (edgeChartDensity_nonneg n a)),ENNReal.toReal_ofReal
        (integral_nonneg (edgeChartDensity_nonneg n a)),div_eq_mul_inv,mul_comm]

def edgeChartPoint (n : ℕ) (x : EdgeConfig n) (i : Fin (n+1)) : ℝ × ℝ :=
  edgeChartEquiv n (x i)

lemma edgeChartPoint_measurable (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun x => edgeChartPoint n x i) :=
  (edgeChartEquiv n).measurable.comp (measurable_pi_apply i)

def edgeChartNoHit (n : ℕ) (S : Set (ℝ × ℝ)) : Set (EdgeConfig n) :=
  {x | ∀ i, edgeChartPoint n x i ∉ S}

lemma edgeChartNoHit_measurable (n : ℕ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    MeasurableSet (edgeChartNoHit n S) := by
  have hh : edgeChartNoHit n S = ⋂ i : Fin (n+1), (fun x => edgeChartPoint n x i) ⁻¹' Sᶜ := by
    ext x
    simp [edgeChartNoHit]
  rw [hh]
  exact MeasurableSet.iInter (fun i => edgeChartPoint_measurable n i hS.compl)

theorem edgeNoPoint_probability_exact (n : ℕ) (a : ℝ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    edgeNoPoint n a S = ((edgeChartProbability n a).real (edgeChartNoHit n S):ℂ) := by
  rw [edgeChart_event_real n a _ (edgeChartNoHit_measurable n S hS)]
  unfold edgeNoPoint edgeOriginalChartExpectation bulkOriginalChartExpectation
  have h (x : EdgeConfig n) :
      ({z : EdgeConfig n | ∀ i, z i ∉ S}.indicator (fun _ => (1:ℂ)))
        (edgeChartProductEquiv n (n+1) x)*(edgeChartDensity n a x:ℂ) =
        (edgeChartNoHit n S).indicator (fun y => (edgeChartDensity n a y:ℂ)) x := by
    have hh : edgeChartProductEquiv n (n+1) x ∈ {z : EdgeConfig n | ∀ i, z i ∉ S} ↔
      x ∈ edgeChartNoHit n S := Iff.rfl
    by_cases he : x ∈ edgeChartNoHit n S
    · rw [Set.indicator_of_mem (hh.2 he),Set.indicator_of_mem he,one_mul]
    · rw [Set.indicator_of_notMem (fun h => he (hh.1 h)),Set.indicator_of_notMem he,zero_mul]
  simp only [Function.comp_def]
  change (∫ x, _ * (edgeChartDensity n a x:ℂ) ∂bulkPhysicalMu (n+1)) /
    (∫ x, (edgeChartDensity n a x:ℂ) ∂bulkPhysicalMu (n+1)) = _
  simp_rw [h]
  rw [integral_indicator (edgeChartNoHit_measurable n S hS),
    integral_complex_ofReal,integral_complex_ofReal,Complex.ofReal_div]
  rfl

#print axioms edgeNoPoint_probability_exact
end
end GinibreWall
