import FermionicReservoir.WeakAxisFiber
import FermionicReservoir.ScalarFiberSquareWeak
import FermionicReservoir.ScalarWeakL1

/-!
# Actual continuous density marginal from one weak coordinate derivative

Even in dimensions where a raw one-coordinate marginal need not
be pointwise continuous, the actual marginal has its own scalar W¹,¹
weak derivative.  The smooth CDF interface then follows with a
quantitative uniform estimate and no hypothesis on the other directions.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

variable {ι : Type*} [Fintype ι]

noncomputable def actualAxisMarginalTensor (b : ℝ × (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, b (t,y)^2

noncomputable def actualAxisMarginalDerivative (b a : ℝ × (ι → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ y, 2 * b (t,y) * a (t,y)

private theorem continuousCompact_global_norm_bound {f : ℝ → ℝ}
    (hC : Continuous f) (hK : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A := by
  obtain ⟨A, hA, hφ⟩ := (hK.isCompact.image hC).isBounded.exists_pos_norm_le
  refine ⟨A, hA.le, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hφ (f x) (mem_image_of_mem f hx)
  · have hzero : f x = 0 := Function.notMem_support.mp (fun h => hx (subset_tsupport _ h))
    rw [hzero, norm_zero]
    exact hA.le

private theorem integrable_bounded_first_mul {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφK : HasCompactSupport φ) {f : ℝ × (ι → ℝ) → ℝ}
    (hfm : Measurable f) (hf : Integrable f (AxisTensorVol ι)) :
    Integrable (fun z => φ z.1 * f z) (AxisTensorVol ι) := by
  obtain ⟨M, _, hM⟩ := continuousCompact_global_norm_bound hφ hφK
  exact (hf.norm.const_mul M).mono'
    ((hφ.measurable.comp measurable_fst).mul hfm).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM z.1) (norm_nonneg (f z)))

theorem actualAxisMarginal_isWeakDerivative (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^ 2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^ 2) (AxisTensorVol ι))
    (hWeak : IsFirstAxisWeakDerivative b a) :
    ScalarWeakDerivative (actualAxisMarginalTensor b) (actualAxisMarginalDerivative b a) := by
  have hLine := weakFirstAxis_has_ae_fiber_primitive b a hb ha hbI haI hWeak
  have hLineSq : ∀ᵐ y : (ι → ℝ) ∂volume,
      ScalarWeakDerivative (fun t => b (t,y)^2) (fun t => 2*b (t,y)*a (t,y)) := by
    filter_upwards [hLine, hbI.prod_left_ae, haI.prod_left_ae] with y hrep hb₂ ha₂
    obtain ⟨C, hC⟩ := hrep
    exact scalar_weak_square_from_fiber_primitive _ _
      (hb.comp (measurable_id.prodMk measurable_const))
      (ha.comp (measurable_id.prodMk measurable_const)) hb₂ ha₂ C hC
  intro φ hφ hφK
  have hφd := hφ.continuous_deriv (by simp)
  have hB := integrable_bounded_first_mul hφd hφK.deriv (hb.pow_const 2) hbI
  have hJM : Measurable (fun z => 2*b z*a z) := (measurable_const.mul hb).mul ha
  have hJI : Integrable (fun z => 2*b z*a z) (AxisTensorVol ι) := by
    simpa only [mul_assoc] using (integrable_mul_of_integrable_squares hb ha hbI haI).const_mul 2
  have hA := integrable_bounded_first_mul hφ.continuous hφK hJM hJI
  calc
    (∫ t, deriv φ t * actualAxisMarginalTensor b t) =
        ∫ z, deriv φ z.1 * b z^2 ∂(AxisTensorVol ι) := by
      simp_rw [actualAxisMarginalTensor, ← integral_const_mul]
      exact (integral_prod _ hB).symm
    _ = ∫ y, ∫ t, deriv φ t * b (t,y)^2 := integral_prod_symm _ hB
    _ = ∫ y, -(∫ t, φ t * (2*b (t,y)*a (t,y))) := by
      apply integral_congr_ae
      exact hLineSq.mono fun y hy => hy φ hφ hφK
    _ = -(∫ y, ∫ t, φ t * (2*b (t,y)*a (t,y))) := integral_neg _
    _ = -(∫ z, φ z.1 * (2*b z*a z) ∂(AxisTensorVol ι)) :=
      congrArg Neg.neg (integral_prod_symm _ hA).symm
    _ = -(∫ t, φ t * actualAxisMarginalDerivative b a t) := by
      apply congrArg Neg.neg
      simp_rw [actualAxisMarginalDerivative, ← integral_const_mul]
      exact integral_prod _ hA

private theorem normalized_axis_product_bound (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^ 2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^ 2) (AxisTensorVol ι))
    (hNorm : (∫ z, b z^2 ∂(AxisTensorVol ι)) = 1) :
    (∫ z, ‖b z * a z‖ ∂(AxisTensorVol ι)) ≤
      Real.sqrt (∫ z, a z^2 ∂(AxisTensorVol ι)) := by
  let A : ℝ := ∫ z, a z^2 ∂(AxisTensorVol ι)
  let R := Real.sqrt A
  have hA : 0 ≤ A := integral_nonneg fun z => sq_nonneg (a z)
  have hRq : R^2 = A := Real.sq_sqrt hA
  by_cases hZ : A = 0
  · have hzero : (fun z => a z ^ 2) =ᵐ[AxisTensorVol ι] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (a z)) haI).mp hZ
    have hIntegralZero : (∫ z, ‖b z * a z‖ ∂(AxisTensorVol ι)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with z hz
      have hza : a z = 0 := by
        change (a z)^2 = 0 at hz
        nlinarith
      simp only [hza, mul_zero, norm_zero, Pi.zero_apply]
    change _ ≤ R
    rw [hIntegralZero]
    exact Real.sqrt_nonneg _
  · have hR : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne hA (fun h => hZ h.symm))
    have hI := integrable_mul_of_integrable_squares hb ha hbI haI
    have hmon : (∫ z, (2*R)*‖b z * a z‖ ∂(AxisTensorVol ι)) ≤
        ∫ z, R^2*b z^2 + a z^2 ∂(AxisTensorVol ι) := by
      apply integral_mono (hI.norm.const_mul _) ((hbI.const_mul _).add haI)
      intro z
      change (2*R)*‖b z * a z‖ ≤ R^2*b z^2 + a z^2
      rw [norm_mul, Real.norm_eq_abs (b z), Real.norm_eq_abs (a z)]
      have hbsq : (R*|b z|)^2 = R^2*b z^2 := by rw [mul_pow, sq_abs]
      nlinarith only [sq_nonneg (R*|b z| - |a z|), hbsq, sq_abs (a z)]
    rw [integral_const_mul, integral_add (hbI.const_mul _) haI,
      integral_const_mul, hNorm, mul_one] at hmon
    change (2*R)*(∫ z, ‖b z*a z‖ ∂(AxisTensorVol ι)) ≤ R^2 + A at hmon
    have hRight : R^2 + A = (2*R)*R := by nlinarith only [hRq]
    have hr : (2*R)*(∫ z, ‖b z*a z‖ ∂(AxisTensorVol ι)) ≤ (2*R)*R :=
      hmon.trans_eq hRight
    exact le_of_mul_le_mul_left hr (by positivity)

theorem actualAxisMarginal_continuous_normalized (b a : ℝ × (ι → ℝ) → ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hbI : Integrable (fun z => b z ^ 2) (AxisTensorVol ι))
    (haI : Integrable (fun z => a z ^ 2) (AxisTensorVol ι))
    (hNorm : (∫ z, b z ^ 2 ∂(AxisTensorVol ι)) = 1)
    (hWeak : IsFirstAxisWeakDerivative b a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ actualAxisMarginalTensor b =ᵐ[volume] g ∧
      (∀ t, 0 ≤ g t ∧ g t ≤ 2*Real.sqrt (∫ z, a z ^ 2 ∂(AxisTensorVol ι))) := by
  have hB : Integrable (actualAxisMarginalTensor b) volume := hbI.integral_prod_left
  have hBmeas : Measurable (actualAxisMarginalTensor b) :=
    ((hb.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (ι → ℝ)))).measurable
  have hBA := integrable_mul_of_integrable_squares hb ha hbI haI
  have hJI : Integrable (fun z => 2*b z*a z) (AxisTensorVol ι) := by
    simpa only [mul_assoc] using hBA.const_mul 2
  have hJ : Integrable (actualAxisMarginalDerivative b a) volume := hJI.integral_prod_left
  obtain ⟨g, hgc, hgEq, hgB⟩ := scalarWeakDerivative_L1_uniform_bound
    (actualAxisMarginalTensor b) (actualAxisMarginalDerivative b a) hBmeas hB hJ
    (actualAxisMarginal_isWeakDerivative b a hb ha hbI haI hWeak)
  have hbound : (∫ t, ‖actualAxisMarginalDerivative b a t‖) ≤
        2*Real.sqrt (∫ z, a z^2 ∂(AxisTensorVol ι)) := by
    calc
      _ ≤ ∫ t, ∫ y, ‖2*b (t,y)*a (t,y)‖ :=
        integral_mono hJ.norm hJI.norm.integral_prod_left
          (fun t => norm_integral_le_integral_norm _)
      _ = ∫ z, ‖2*b z*a z‖ ∂(AxisTensorVol ι) := (integral_prod _ hJI.norm).symm
      _ = 2 * (∫ z, ‖b z*a z‖ ∂(AxisTensorVol ι)) := by
        simp_rw [mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        rw [integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (normalized_axis_product_bound b a hb ha hbI haI hNorm) (by norm_num)
  refine ⟨fun t => max (g t) 0, hgc.max continuous_const, ?_, ?_⟩
  · filter_upwards [hgEq] with t ht
    rw [← ht]
    exact (max_eq_left (integral_nonneg (fun _ => sq_nonneg _))).symm
  · intro t
    refine ⟨le_max_right _ _, max_le ?_ (by positivity)⟩
    exact (le_abs_self (g t)).trans ((hgB t).trans hbound)

end FermionicReservoir
