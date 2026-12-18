import ZwartMarkedLikelihood
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators
namespace ZwartEmpty

abbrev MarkedPath (Mark : Type*) := ℕ×(ℕ→ℝ×Mark)

noncomputable def uniformTimes (T : ℝ) : Measure ℝ :=
  (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc 0 T)

theorem uniform_times_probability {T : ℝ} (hT : 0<T) : IsProbabilityMeasure (uniformTimes T) := by
  constructor
  rw [uniformTimes,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,
    smul_eq_mul,ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr hT).ne') ENNReal.ofReal_ne_top]

def padMarks {Mark : Type*} [Inhabited Mark] (n : ℕ) (a : Fin n→ℝ×Mark) : MarkedPath Mark :=
  (n,fun j=>if hj : j<n then a ⟨j,hj⟩ else (0,default))

theorem padMarks_measurable {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark] (n : ℕ) :
    Measurable (padMarks (Mark:=Mark) n) := by
  unfold padMarks
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro j
  by_cases h : j<n
  · have hm : Measurable (fun w : Fin n→ℝ×Mark=>w ⟨j,h⟩) := measurable_pi_apply _
    simpa [h] using hm
  · have hm : Measurable (fun _ : Fin n→ℝ×Mark=>((0,default) : ℝ×Mark)) := measurable_const
    simpa [h] using hm

noncomputable def conditionalMarks {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    (T : ℝ) (marks : Measure Mark) (n : ℕ) : Measure (MarkedPath Mark) :=
  (Measure.pi (fun _ : Fin n=>(uniformTimes T).prod marks)).map (padMarks n)

theorem conditionalMarks_probability {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    {T : ℝ} (hT : 0<T) (marks : Measure Mark) [IsProbabilityMeasure marks] (n : ℕ) :
    IsProbabilityMeasure (conditionalMarks T marks n) := by
  letI := uniform_times_probability hT
  exact Measure.isProbabilityMeasure_map (padMarks_measurable n).aemeasurable

theorem conditionalMarks_count {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    (T : ℝ) (marks : Measure Mark) (n : ℕ) :
    ∀ᵐ p ∂conditionalMarks T marks n,p.1=n := by
  unfold conditionalMarks
  change ∀ᵐ p ∂(Measure.pi (fun _ : Fin n=>(uniformTimes T).prod marks)).map (padMarks n),
    p.1∈({n}:Set ℕ)
  rw [ae_map_iff (padMarks_measurable n).aemeasurable
    (measurable_fst (measurableSet_singleton n))]
  exact .of_forall fun _=>rfl

noncomputable def physicalMarkedLaw {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    (T rate : ℝ≥0) (marks : Measure Mark) : Measure (MarkedPath Mark) :=
  markedLaw (T*rate) (conditionalMarks T marks)

noncomputable def physicalLikelihood (T rate ref : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp ((T:ℝ)*((ref:ℝ)-rate))*((rate:ℝ)/ref)^n

theorem physical_likelihood_exact (T rate ref : ℝ≥0) (hT : 0<T) (hr : 0<ref) (n : ℕ) :
    likelihoodAt (T*rate) (T*ref) n=physicalLikelihood T rate ref n := by
  unfold likelihoodAt physicalLikelihood
  push_cast
  rw [←mul_sub]
  have hT0 : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
  rw [mul_div_mul_left _ _ hT0]

theorem marked_path_likelihood {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    (T rate ref : ℝ≥0) (hT : 0<T) (hr : 0<ref) (marks : Measure Mark) :
    (physicalMarkedLaw T ref marks).withDensity (fun p=>ENNReal.ofReal (physicalLikelihood T rate ref p.1))=
      physicalMarkedLaw T rate marks := by
  simp_rw [←physical_likelihood_exact T rate ref hT hr]
  exact markedLaw_change_of_rate _ _ (mul_pos hT hr) _ Prod.fst (conditionalMarks_count T marks)

theorem physical_likelihood_square {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]
    (T rate ref : ℝ≥0) (hT : 0<T) (hr : 0<ref) (marks : Measure Mark) [IsProbabilityMeasure marks] :
    (∫⁻ p,(ENNReal.ofReal (physicalLikelihood T rate ref p.1))^2 ∂physicalMarkedLaw T ref marks) =
      ENNReal.ofReal (Real.exp ((T:ℝ)*((rate:ℝ)-ref)^2/ref)) := by
  simp_rw [←physical_likelihood_exact T rate ref hT hr]
  rw [physicalMarkedLaw,markedLaw_second_moment _ _ (mul_pos hT hr) _
    (conditionalMarks_probability (by exact_mod_cast hT) marks) Prod.fst (conditionalMarks_count T marks)]
  push_cast
  congr 2
  have hT0 : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
  have hr0 : (ref:ℝ)≠0 := by exact_mod_cast hr.ne'
  field_simp [hT0,hr0] <;> ring

end ZwartEmpty
