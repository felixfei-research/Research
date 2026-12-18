import NashFiniteJointTests
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def boxGauge (n : ℕ) (p : Joint) : LocalEdge n→ℝ :=
  observationsGauge edgeLeft edgeRight (boxSpinProjection n p.2) (internalDisorder n p.1)

lemma boxGauge_measurable (n : ℕ) : Measurable (boxGauge n) := by
  apply measurable_pi_lambda; intro e
  have h₁ : Measurable (fun p : Joint=>pair (boxSpinProjection n p.2) e.val.1 e.val.2) :=
    (measurable_of_finite (fun s : Spin (Fin n)=>pair s e.val.1 e.val.2)).comp ((boxSpinProjection_measurable n).comp measurable_snd)
  have h₂ : Measurable (fun p : Joint=>internalDisorder n p.1 e) :=
    (measurable_pi_apply (internalEdge e)).comp measurable_fst
  exact h₁.mul h₂

theorem finite_gauged_measure_actual (n : ℕ) (α β : ℝ) :
    MeasurePreserving (boxGauge n) (finiteJoint n α β) (physicalLaw n α β) := by
  refine ⟨boxGauge_measurable n,?_⟩
  let μ := (finiteJoint n α β).map (boxGauge n)
  let ν := physicalLaw n α β
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (boxGauge_measurable n).aemeasurable
  have hν : IsProbabilityMeasure ν := inferInstance
  change μ=ν
  ext S hS
  let f := S.indicator (fun _=> (1:ℝ))
  have hm : Measurable f := measurable_const.indicator hS
  have hb (x : LocalEdge n→ℝ) : |f x|≤1 := by
    by_cases H : x∈S <;> simp [f,H]
  have H := finiteJoint_actual_gauge n α β hm hb
  change (∫ p,f (boxGauge n p) ∂finiteJoint n α β)=∫ J,f J ∂ν at H
  rw [← integral_map (boxGauge_measurable n).aemeasurable hm.aestronglyMeasurable] at H
  change (∫ J,f J ∂μ) = ∫ J,f J ∂ν at H
  simp only [f,integral_indicator hS,integral_const,smul_eq_mul,mul_one,MeasureTheory.measureReal_def,Measure.restrict_apply_univ] at H
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ S) (measure_ne_top ν S)).mp H

#print axioms finite_gauged_measure_actual
end NishimoriCoexistence
