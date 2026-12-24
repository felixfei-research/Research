/-
Exact dilation of the distributional gradient against physical compact
C¹ tests. The profile itself need not be C¹ across the charge sheet.
Both Bochner products must be integrable, so equality is not totalized
at a nonintegrable test.
-/
import JelliumActualTwoFieldInfima
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support

open Set MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace JelliumGroundResponse

def scaleGradient (R : ℝ) (A : Space → Space) (x : Space) : Space := A (R⁻¹ • x)

def ActualWeakGradient (F : Space → ℝ) (A : Space → Space) : Prop :=
  ∀ (φ : Space → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ v : Space,
    Integrable (fun x => F x * fderiv ℝ φ x v) ∧
    Integrable (fun x => φ x * ⟪A x,v⟫_ℝ) ∧
    (∫ x, F x * fderiv ℝ φ x v) = -(∫ x, φ x * ⟪A x,v⟫_ℝ)

theorem actual_weak_gradient_dilation (R : ℝ) (hR : 0 < R)
    (F : Space → ℝ) (A : Space → Space) (hA : ActualWeakGradient F A) :
    ActualWeakGradient (scaleProfile R F) (scaleGradient R A) := by
  intro φ hφ hφc v
  let L : Space →L[ℝ] Space := R • ContinuousLinearMap.id ℝ Space
  let e : Space ≃ₜ Space := Homeomorph.smul (Units.mk0 R hR.ne')
  let ψ : Space → ℝ := fun y => φ (R • y)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp L.contDiff
  have hψc : HasCompactSupport ψ :=
    show HasCompactSupport (φ ∘ e) from hφc.comp_homeomorph e
  have hBack (x : Space) : R • (R⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hDer (y : Space) : fderiv ℝ ψ y v = R * fderiv ℝ φ (R • y) v := by
    have ha : HasFDerivAt φ (fderiv ℝ φ (R • y)) (R • y) :=
      (hφ.differentiable (by decide) (R • y)).hasFDerivAt
    have hd : HasFDerivAt ψ ((fderiv ℝ φ (R • y)).comp L) y :=
      ha.comp y L.hasFDerivAt
    rw [hd.fderiv]
    change fderiv ℝ φ (R • y) (R • v) = _
    simp only [map_smul,smul_eq_mul]
  have h1 (x : Space) : scaleProfile R F x * fderiv ℝ φ x v =
      F (R⁻¹ • x) * fderiv ℝ ψ (R⁻¹ • x) v := by
    rw [hDer,hBack]
    unfold scaleProfile
    ring
  have h2 (x : Space) : φ x * ⟪scaleGradient R A x,v⟫_ℝ =
      ψ (R⁻¹ • x) * ⟪A (R⁻¹ • x),v⟫_ℝ := by
    simp only [scaleGradient,ψ,hBack]
  rcases hA ψ hψ hψc v with ⟨hI,hJ,hIBP⟩
  have hDim : Module.finrank ℝ Space = 3 := by simp [Space]
  have hScale (p : Space → ℝ) :
      (∫ x, p (R⁻¹ • x)) = R^3 * ∫ x, p x := by
    simpa only [hDim,smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space) p hR.le
  refine ⟨(hI.comp_smul (inv_ne_zero hR.ne')).congr
      (Filter.Eventually.of_forall fun x => (h1 x).symm),
    (hJ.comp_smul (inv_ne_zero hR.ne')).congr
      (Filter.Eventually.of_forall fun x => (h2 x).symm),?_⟩
  calc
    _ = ∫ x, F (R⁻¹ • x) * fderiv ℝ ψ (R⁻¹ • x) v :=
      integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = R^3 * ∫ y, F y * fderiv ℝ ψ y v := hScale (fun y => F y * fderiv ℝ ψ y v)
    _ = -(R^3 * ∫ y, ψ y * ⟪A y,v⟫_ℝ) := by rw [hIBP,mul_neg]
    _ = -(∫ x, ψ (R⁻¹ • x) * ⟪A (R⁻¹ • x),v⟫_ℝ) := congrArg Neg.neg (hScale (fun y => ψ y * ⟪A y,v⟫_ℝ)).symm
    _ = _ := congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall h2)).symm

end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_weak_gradient_dilation
