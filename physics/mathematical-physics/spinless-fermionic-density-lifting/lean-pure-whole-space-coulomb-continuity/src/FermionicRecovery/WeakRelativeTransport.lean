import FermionicRecovery.ActualPairRelativeChart
import FermionicCompactness.PhysicalWeakCoordinateShifts

/-!
# Relative-coordinate derivatives are actual derivatives of the pulled-back state
The first lemma combines literal weak test identities, proving the product
integrability needed to split the integrals. The second lemma transports
one genuine weak derivative through a continuous linear volume chart by
pulling back its smooth compact tests. Neither derivative is supplied by
an effective model.
-/
open MeasureTheory Set Filter Function
open scoped ContDiff
namespace FermionicRecovery
set_option maxHeartbeats 900000

section Combining
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem L2_test {f : X → ℝ} (hC : Continuous f) (hS : HasCompactSupport f) :
    MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).mpr
  exact (hC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hS.mul_right)

theorem weakDerivative_smul_sub
    (u a b : X → ℝ) (hu : MemLp u 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (v w : X) (α : ℝ)
    (hV : FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) v u a)
    (hW : FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) w u b) :
    FermionicReservoir.IsWeakDirectionalDerivative (μ := μ)
      (α • (v-w)) u (fun x => α*(a x-b x)) := by
  intro φ hφ hS
  have hD (e : X) : MemLp (fun x => fderiv ℝ φ x e) 2 μ :=
    L2_test ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hS.fderiv_apply ℝ e)
  have hφ₂ : MemLp φ 2 μ := L2_test hφ.continuous hS
  have hLeft (e : X) : Integrable (fun x => fderiv ℝ φ x e * u x) μ :=
    (hD e).integrable_mul hu
  have hRightA : Integrable (fun x => φ x * a x) μ := hφ₂.integrable_mul ha
  have hRightB : Integrable (fun x => φ x * b x) μ := hφ₂.integrable_mul hb
  have hEq (x : X) : fderiv ℝ φ x (α • (v-w)) * u x =
      α * (fderiv ℝ φ x v * u x-fderiv ℝ φ x w * u x) := by
    rw [map_smul,map_sub,smul_eq_mul]
    ring
  have hEqR (x : X) : φ x * (α*(a x-b x)) = α*(φ x * a x-φ x * b x) := by ring
  simp_rw [hEq,hEqR,integral_const_mul]
  rw [integral_sub (hLeft v) (hLeft w), integral_sub hRightA hRightB, hV φ hφ hS, hW φ hφ hS]
  ring

end Combining

section Transporting
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Transport actual weak tests rather than postulating covariance. -/
theorem transportWeakDerivativeCLE
    (T : X ≃L[ℝ] Y) {μ : Measure X} {ν : Measure Y} (hT : MeasurePreserving T μ ν)
    (v : X) (u q : X → ℝ)
    (hW : FermionicReservoir.IsWeakDirectionalDerivative (μ := μ) v u q) :
    FermionicReservoir.IsWeakDirectionalDerivative (μ := ν) (T v) (u ∘ T.symm) (q ∘ T.symm) := by
  intro φ hφ hK
  let e := T.toHomeomorph.toMeasurableEquiv
  have hMP : MeasurePreserving e μ ν := hT
  have hC : ContDiff ℝ ∞ (φ ∘ T) := hφ.comp T.contDiff
  have hS : HasCompactSupport (φ ∘ T) := by
    apply HasCompactSupport.of_support_subset_isCompact (hK.isCompact.image T.symm.continuous)
    intro X hx
    exact ⟨T X,subset_tsupport _ hx,T.symm_apply_apply X⟩
  have hChain (x : X) :
      fderiv ℝ (φ ∘ T) x v = fderiv ℝ φ (T x) (T v) := by
    have hx :=
      ((hφ.differentiable (by simp) (T x)).hasFDerivAt).comp x T.toContinuousLinearMap.hasFDerivAt
    rw [hx.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  calc
    _ = ∫ x, fderiv ℝ φ (T x) (T v) * u x ∂μ := by
      have h := hMP.integral_comp' (fun z => fderiv ℝ φ z (T v) * u (T.symm z))
      change (∫ x, fderiv ℝ φ (T x) (T v)*u (T.symm (T x)) ∂μ) =
        (∫ z, fderiv ℝ φ z (T v)*u (T.symm z) ∂ν) at h
      simpa only [Function.comp_apply,T.symm_apply_apply] using h.symm
    _ = ∫ x, fderiv ℝ (φ ∘ T) x v * u x ∂μ := by simp_rw [hChain]
    _ = -(∫ x, (φ ∘ T) x * q x ∂μ) := hW _ hC hS
    _ = _ := by
      apply congrArg Neg.neg
      have h := hMP.integral_comp' (fun z => φ z*q (T.symm z))
      change (∫ x, φ (T x)*q (T.symm (T x)) ∂μ) = (∫ z, φ z*q (T.symm z) ∂ν) at h
      simpa only [Function.comp_apply,T.symm_apply_apply] using h

end Transporting
end FermionicRecovery
