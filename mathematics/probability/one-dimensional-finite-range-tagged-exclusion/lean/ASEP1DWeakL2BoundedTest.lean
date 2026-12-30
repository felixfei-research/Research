import ASEP1DCountableHilbertWeak
import ASEPActualPalmMarkedL1PointwiseLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def boundedTestLp {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:α→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C):Lp ℝ 2 μ:=
  (MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact hC x)).toLp f
theorem boundedTestLp_inner {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (f:α→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C) (u:Lp ℝ 2 μ):
    inner ℝ (boundedTestLp μ f hf C hC) u=∫x,f x*u x∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (MemLp.of_bound (p:=2) hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact hC x))] with x h
  change (boundedTestLp μ f hf C hC) x=f x at h
  rw [h]
  simp [mul_comm]
theorem weakL2_boundedTest {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (u:Lp ℝ 2 μ) (hU:∀v,Tendsto (fun n=>inner ℝ v (U n)) atTop (𝓝 (inner ℝ v u)))
    (f:α→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀x,|f x|≤C):
    Tendsto (fun n=>∫x,f x*U n x∂μ) atTop (𝓝 (∫x,f x*u x∂μ)):=by
  have H:=hU (boundedTestLp μ f hf C hC)
  simp_rw [boundedTestLp_inner] at H
  exact H
def realSignTest (x:ℝ):ℝ:=if 0≤x then 1 else -1
theorem realSignTest_measurable:Measurable realSignTest:=measurable_const.ite measurableSet_Ici measurable_const
theorem realSignTest_bound (x:ℝ):|realSignTest x|≤1:=by unfold realSignTest;split_ifs<;>norm_num
theorem realSignTest_mul_self (x:ℝ):realSignTest x*x=|x|:=by
  unfold realSignTest
  split_ifs with h
  · rw [one_mul,abs_of_nonneg h]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
theorem weakL2_L1lower {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (U:ℕ→Lp ℝ 2 μ) (u:Lp ℝ 2 μ) (hU:∀v,Tendsto (fun n=>inner ℝ v (U n)) atTop (𝓝 (inner ℝ v u)))
    (C:ℝ) (hC:∀n,(∫x,|U n x|∂μ)≤C):
    (∫x,|u x|∂μ)≤C:=by
  let f:=realSignTest ∘ (u:α→ℝ)
  have hf:=realSignTest_measurable.comp (Lp.stronglyMeasurable u).measurable
  have hF:∀x,|f x|≤1:=fun x=>realSignTest_bound _
  have H:=weakL2_boundedTest μ U u hU f hf 1 hF
  have e:(∫x,f x*u x∂μ)=∫x,|u x|∂μ:=by apply integral_congr_ae;exact Eventually.of_forall fun x=>realSignTest_mul_self _
  rw [←e]
  apply le_of_tendsto H
  apply Eventually.of_forall
  intro n
  have hI:Integrable (U n:α→ℝ) μ:=(Lp.memLp (U n)).integrable (by norm_num)
  have hM:Integrable (fun x=>f x*U n x) μ:=by
    have E:=hI.bdd_mul hf.stronglyMeasurable.aestronglyMeasurable ⟨1,fun x=>by rw [Real.norm_eq_abs];exact hF x⟩
    simpa only [mul_comm] using E
  apply (integral_mono hM hI.abs (fun x=>?_)).trans (hC n)
  exact (le_abs_self _).trans (by rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right (hF x) (abs_nonneg (U n x))])
#print axioms boundedTestLp_inner
#print axioms weakL2_boundedTest
#print axioms realSignTest_measurable
#print axioms realSignTest_bound
#print axioms realSignTest_mul_self
#print axioms weakL2_L1lower
end
end ASEP1D
