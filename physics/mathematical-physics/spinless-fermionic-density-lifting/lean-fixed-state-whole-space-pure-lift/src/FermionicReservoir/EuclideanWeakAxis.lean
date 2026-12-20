import FermionicReservoir.WeakAxisMarginal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import FermionicReservoir.Providers.DerivProd

/-!
# Transfer the literal Euclidean weak coordinate derivative to the actual marginal
The chart is both Lebesgue-measure preserving and a continuous linear
isomorphism. In particular the first-axis Fubini theorem from WeakAxisMarginal
applies to actual Euclidean weak tests and not to a supplied line derivative.
The split coordinate is arbitrary, including the first axis of the cell CDF.
-/

open MeasureTheory Set
open scoped ContDiff
namespace FermionicReservoir

variable {d : ℕ}

noncomputable def euclidAxisMeasurable (i : Fin (d+1)) :
    EuclideanSpace ℝ (Fin (d+1)) ≃ᵐ ℝ × (Fin d → ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin (d+1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i)

theorem euclidAxisMeasurable_fst (i : Fin (d+1)) (x : EuclideanSpace ℝ (Fin (d+1))) :
    (euclidAxisMeasurable i x).1 = x i := rfl

theorem euclidAxisMeasurable_snd (i : Fin (d+1)) (x : EuclideanSpace ℝ (Fin (d+1))) (j : Fin d) :
    (euclidAxisMeasurable i x).2 j = x (i.succAbove j) := rfl

theorem euclidAxisMeasurable_preserving (i : Fin (d+1)) :
    MeasurePreserving (euclidAxisMeasurable i) volume (AxisTensorVol (Fin d)) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1)))

private noncomputable def euclidAxisLinear (i : Fin (d+1)) :
    EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ) where
  toEquiv := (euclidAxisMeasurable i).toEquiv
  map_add' x y := by
    change euclidAxisMeasurable i (x+y) = euclidAxisMeasurable i x + euclidAxisMeasurable i y
    apply Prod.ext
    · simp [euclidAxisMeasurable_fst, PiLp.add_apply]
    · funext j
      simp [euclidAxisMeasurable_snd, PiLp.add_apply]
  map_smul' c x := by
    change euclidAxisMeasurable i (c • x) = c • euclidAxisMeasurable i x
    apply Prod.ext
    · simp [euclidAxisMeasurable_fst, PiLp.smul_apply]
    · funext j
      simp [euclidAxisMeasurable_snd, PiLp.smul_apply]

noncomputable def euclidAxisCLE (i : Fin (d+1)) :
    EuclideanSpace ℝ (Fin (d+1)) ≃L[ℝ] ℝ × (Fin d → ℝ) :=
  (euclidAxisLinear i).toContinuousLinearEquiv

private theorem euclidAxisCLE_basis (i : Fin (d+1)) (h : ℝ) :
    euclidAxisCLE i (EuclideanSpace.single i h) = (h,0) := by
  change euclidAxisMeasurable i (EuclideanSpace.single i h) = (h,0)
  apply Prod.ext
  · simp [euclidAxisMeasurable_fst, EuclideanSpace.single_apply]
  · funext j
    simp [euclidAxisMeasurable_snd, EuclideanSpace.single_apply, Fin.succAbove_ne]

def IsWeakEuclidCoordDerivative (i : Fin (d+1)) (u a : EuclideanSpace ℝ (Fin (d+1)) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin (d+1)) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * u x) = -(∫ x, φ x * a x)

private theorem euclidChart_real_axis_deriv {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (t : ℝ) (y : Fin d → ℝ) :
    deriv (fun s => φ (s,y)) t = fderiv ℝ φ (t,y) (1,0) := by
  have hLine : HasDerivAt (fun s : ℝ => (s,y)) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  exact (HasFDerivAt.comp_hasDerivAt t
    ((hφ.differentiable (by simp) (t,y)).hasFDerivAt) hLine).deriv

/-- The genuine first-axis test identity after a concrete measure-preserving coordinate change. -/
theorem euclidCoordWeakDerivative_to_axis (i : Fin (d+1))
    (u a : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (h : IsWeakEuclidCoordDerivative i u a) :
    IsFirstAxisWeakDerivative (u ∘ (euclidAxisMeasurable i).symm)
      (a ∘ (euclidAxisMeasurable i).symm) := by
  intro φ hφ hφK
  let E := euclidAxisCLE i
  let e := euclidAxisMeasurable i
  have hMP : MeasurePreserving e volume (AxisTensorVol (Fin d)) :=
    euclidAxisMeasurable_preserving i
  have hC : ContDiff ℝ ∞ (φ ∘ E) := hφ.comp E.contDiff
  have hK : HasCompactSupport (φ ∘ E) := by
    apply HasCompactSupport.of_support_subset_isCompact (hφK.isCompact.image E.symm.continuous)
    intro x hx
    exact ⟨E x, subset_tsupport _ hx, E.symm_apply_apply x⟩
  have he (x : EuclideanSpace ℝ (Fin (d+1))) : E x = e x := rfl
  have hDir (x : EuclideanSpace ℝ (Fin (d+1))) :
      deriv (fun t => φ (t,(e x).2)) (e x).1 =
        fderiv ℝ (φ ∘ E) x (EuclideanSpace.single i 1) := by
    have hc := ((hφ.differentiable (by simp) (E x)).hasFDerivAt).comp x
      E.toContinuousLinearMap.hasFDerivAt
    rw [← he x, euclidChart_real_axis_deriv hφ, hc.fderiv,
      ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ φ (E x) ((euclidAxisCLE i) (EuclideanSpace.single i 1))
    rw [euclidAxisCLE_basis]
  calc
    _ = ∫ x, deriv (fun t => φ (t,(e x).2)) (e x).1 * u x := by
      simpa only [e, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
        (hMP.integral_comp' (fun z =>
          deriv (fun t => φ (t,z.2)) z.1 * (u ∘ e.symm) z)).symm
    _ = ∫ x, fderiv ℝ (φ ∘ E) x (EuclideanSpace.single i 1) * u x := by
      simp_rw [hDir]
    _ = -(∫ x, (φ ∘ E) x * a x) := h _ hC hK
    _ = _ := by
      apply congrArg Neg.neg
      simpa only [Function.comp_apply, he, e, MeasurableEquiv.symm_apply_apply] using
        (hMP.integral_comp' (fun z => φ z * (a ∘ e.symm) z))

/-- Actual continuous first marginal for a Euclidean square-integrable amplitude. -/
theorem euclidCoordSquareMarginal_continuous_normalized (i : Fin (d+1))
    (u a : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (hu : Measurable u) (ha : Measurable a)
    (hu₂ : Integrable (fun x => u x ^ 2) volume) (ha₂ : Integrable (fun x => a x ^ 2) volume)
    (hNorm : (∫ x, u x ^ 2) = 1) (hWeak : IsWeakEuclidCoordDerivative i u a) :
    ∃ g : ℝ → ℝ, Continuous g ∧
      (fun t => ∫ y, u ((euclidAxisMeasurable i).symm (t,y)) ^ 2) =ᵐ[volume] g ∧
      (∀ t, 0 ≤ g t ∧ g t ≤ 2*Real.sqrt (∫ x, a x ^ 2)) := by
  let e := euclidAxisMeasurable i
  have hm := MeasurePreserving.symm e (euclidAxisMeasurable_preserving i)
  have h₂ : (∫ z, (a ∘ e.symm) z ^ 2 ∂(AxisTensorVol (Fin d))) = ∫ x, a x ^ 2 :=
    hm.integral_comp' (fun x => a x ^ 2)
  have h₁ : (∫ z, (u ∘ e.symm) z ^ 2 ∂(AxisTensorVol (Fin d))) = ∫ x, u x ^ 2 :=
    hm.integral_comp' (fun x => u x ^ 2)
  obtain ⟨g, hg, hgEq, hgB⟩ := actualAxisMarginal_continuous_normalized
    (u ∘ e.symm) (a ∘ e.symm) (hu.comp e.symm.measurable) (ha.comp e.symm.measurable)
    (hm.integrable_comp_of_integrable hu₂) (hm.integrable_comp_of_integrable ha₂)
    (h₁.trans hNorm) (euclidCoordWeakDerivative_to_axis i u a hWeak)
  refine ⟨g, hg, hgEq, fun t => ?_⟩
  simpa only [h₂] using hgB t

end FermionicReservoir
