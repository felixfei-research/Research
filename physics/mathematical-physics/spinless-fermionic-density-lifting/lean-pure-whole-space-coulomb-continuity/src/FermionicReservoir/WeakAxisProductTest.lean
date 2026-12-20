import FermionicReservoir.TensorTestUniqueness
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From the literal first weak derivative to almost every fixed line test

For the actual distributional first derivative on ℝ × (ι → ℝ), each
fixed compact smooth one-dimensional test identity holds for almost
every transverse variable. No preexisting ACL representative, derivative
on a line, or integrability of the transverse residual is supplied.
A subsequent countable selection is needed before passing to all tests.
-/

open scoped Topology ContDiff BigOperators
open Filter Set MeasureTheory

namespace FermionicReservoir

theorem integrable_mul_of_integrable_squares {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hfM : Measurable f) (hgM : Measurable g)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine ((hf.add hg).div_const 2).mono' (hfM.mul hgM).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private theorem continuousCompact_integrable_square {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {f : α → ℝ}
    (hC : Continuous f) (hK : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) μ := by
  exact (hC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right)

variable {ι : Type*} [Fintype ι]

noncomputable abbrev AxisTensorVol (ι : Type*) [Fintype ι] :
    Measure (ℝ × (ι → ℝ)) := (volume : Measure ℝ).prod (volume : Measure (ι → ℝ))

def IsFirstAxisWeakDerivative (b a : ℝ × (ι → ℝ) → ℝ) : Prop :=
  ∀ φ : ℝ × (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, deriv (fun t => φ (t,z.2)) z.1 * b z ∂(AxisTensorVol ι)) =
      -(∫ z, φ z * a z ∂(AxisTensorVol ι))

noncomputable def lineTestResidual (b a : ℝ × (ι → ℝ) → ℝ) (η : ℝ → ℝ)
    (y : ι → ℝ) : ℝ :=
  ∫ t, deriv η t * b (t,y) + η t * a (t,y)

theorem lineTestResidual_measurable (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) :
    Measurable (lineTestResidual b a η) := by
  have hηd := (hη.continuous_deriv (by simp)).measurable
  have hM : Measurable (fun z : ℝ × (ι → ℝ) => deriv η z.1 * b z + η z.1 * a z) :=
    ((hηd.comp measurable_fst).mul hb).add
      ((hη.continuous.measurable.comp measurable_fst).mul ha)
  exact (hM.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))).measurable

private theorem lineTestResidual_weighted (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^2) (AxisTensorVol ι))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηK : HasCompactSupport η)
    {ξ : (ι → ℝ) → ℝ} (hξ : Measurable ξ) (hξI : Integrable (fun y => ξ y ^ 2) volume) :
    Integrable (fun z : ℝ × (ι → ℝ) =>
      (deriv η z.1 * ξ z.2) * b z + (η z.1 * ξ z.2) * a z) (AxisTensorVol ι) := by
  have hηd := (hη.continuous_deriv (by simp)).measurable
  have hD := continuousCompact_integrable_square (μ := (volume : Measure ℝ))
    (hη.continuous_deriv (by simp)) hηK.deriv
  have hS := continuousCompact_integrable_square (μ := (volume : Measure ℝ)) hη.continuous hηK
  have hD₂ : Integrable (fun z : ℝ × (ι → ℝ) => (deriv η z.1 * ξ z.2)^2) (AxisTensorVol ι) := by
    simpa only [mul_pow] using hD.mul_prod hξI
  have hS₂ : Integrable (fun z : ℝ × (ι → ℝ) => (η z.1 * ξ z.2)^2) (AxisTensorVol ι) := by
    simpa only [mul_pow] using hS.mul_prod hξI
  exact (integrable_mul_of_integrable_squares
    ((hηd.comp measurable_fst).mul (hξ.comp measurable_snd)) hb hD₂ hbI).add
      (integrable_mul_of_integrable_squares
        ((hη.continuous.measurable.comp measurable_fst).mul (hξ.comp measurable_snd)) ha hS₂ haI)

theorem lineTestResidual_locallyIntegrable (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^2) (AxisTensorVol ι))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηK : HasCompactSupport η) :
    LocallyIntegrable (lineTestResidual b a η) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  let ξ : (ι → ℝ) → ℝ := K.indicator (fun _ => (1 : ℝ))
  have hξ : Measurable ξ := measurable_const.indicator hK.measurableSet
  have hξI : Integrable (fun y => ξ y ^ 2) volume := by
    have he (y : ι → ℝ) : ξ y ^ 2 = ξ y := by
      by_cases hy : y ∈ K <;> simp [ξ, hy]
    simp_rw [he]
    exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne)
  have hJ := (lineTestResidual_weighted b a hb ha hbI haI hη hηK hξ hξI).integral_prod_right
  rw [← integrable_indicator_iff hK.measurableSet]
  refine hJ.congr ?_
  filter_upwards with y
  by_cases hy : y ∈ K <;>
    simp [ξ, hy, lineTestResidual]

theorem ae_lineTestResidual_zero (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^2) (AxisTensorVol ι))
    (hweak : IsFirstAxisWeakDerivative b a)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηK : HasCompactSupport η) :
    lineTestResidual b a η =ᵐ[volume] 0 := by
  apply ae_zero_of_locallyIntegrable_tensor_tests _ (lineTestResidual_measurable b a hb ha hη)
    (lineTestResidual_locallyIntegrable b a hb ha hbI haI hη hηK)
  intro l u n
  let ξ := smoothTensorBoxTest l u n
  let φ (z : ℝ × (ι → ℝ)) := η z.1 * ξ z.2
  have hξC := smoothTensorBoxTest_contDiff l u n
  have hξK := smoothTensorBoxTest_hasCompactSupport l u n
  have hφC : ContDiff ℝ ∞ φ := (hη.comp contDiff_fst).mul (hξC.comp contDiff_snd)
  have hφK : HasCompactSupport φ := by
    apply HasCompactSupport.of_support_subset_isCompact (hηK.isCompact.prod hξK.isCompact)
    intro z hz
    have hne : η z.1 * ξ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
      subset_tsupport _ (right_ne_zero_of_mul hne)⟩
  have hφd (z : ℝ × (ι → ℝ)) : deriv (fun t => φ (t,z.2)) z.1 = deriv η z.1 * ξ z.2 := by
    change deriv (fun t : ℝ => η t * ξ z.2) z.1 = deriv η z.1 * ξ z.2
    exact (((hη.differentiable (by simp) z.1).hasDerivAt).mul_const (ξ z.2)).deriv
  have hEq := hweak φ hφC hφK
  simp_rw [hφd] at hEq
  have hξI := continuousCompact_integrable_square (μ := (volume : Measure (ι → ℝ))) hξC.continuous hξK
  have hD := continuousCompact_integrable_square (μ := (volume : Measure ℝ))
    (hη.continuous_deriv (by simp)) hηK.deriv
  have hS := continuousCompact_integrable_square (μ := (volume : Measure ℝ)) hη.continuous hηK
  have hD₂ : Integrable (fun z : ℝ × (ι → ℝ) => (deriv η z.1 * ξ z.2)^2) (AxisTensorVol ι) := by
    simpa only [mul_pow] using hD.mul_prod hξI
  have hS₂ : Integrable (fun z : ℝ × (ι → ℝ) => (η z.1 * ξ z.2)^2) (AxisTensorVol ι) := by
    simpa only [mul_pow] using hS.mul_prod hξI
  have hB : Integrable (fun z : ℝ × (ι → ℝ) => deriv η z.1 * ξ z.2 * b z)
      (AxisTensorVol ι) := integrable_mul_of_integrable_squares
    (((hη.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
      (hξC.continuous.measurable.comp measurable_snd)) hb hD₂ hbI
  have hA : Integrable (fun z : ℝ × (ι → ℝ) => η z.1 * ξ z.2 * a z)
      (AxisTensorVol ι) := integrable_mul_of_integrable_squares
    ((hη.continuous.measurable.comp measurable_fst).mul
      (hξC.continuous.measurable.comp measurable_snd)) ha hS₂ haI
  have hin (y : ι → ℝ) : ξ y * lineTestResidual b a η y =
      ∫ t, (deriv η t * ξ y) * b (t,y) + (η t * ξ y) * a (t,y) := by
    rw [lineTestResidual, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  change (∫ y, ξ y * lineTestResidual b a η y) = 0
  simp_rw [hin]
  let G (z : ℝ × (ι → ℝ)) := deriv η z.1 * ξ z.2 * b z + η z.1 * ξ z.2 * a z
  have hG : Integrable G (AxisTensorVol ι) := hB.add hA
  change (∫ y : ι → ℝ, ∫ t : ℝ, G (t,y)) = 0
  rw [← integral_prod_symm G hG]
  change (∫ z, deriv η z.1 * ξ z.2 * b z + η z.1 * ξ z.2 * a z ∂(AxisTensorVol ι)) = 0
  rw [integral_add hB hA]
  change (∫ z, (deriv η z.1 * ξ z.2) * b z ∂(AxisTensorVol ι)) +
    (∫ z, φ z * a z ∂(AxisTensorVol ι)) = 0
  rw [hEq, neg_add_cancel]

end FermionicReservoir
