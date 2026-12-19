import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace GinibreWall
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]

def stripLaplaceObservable (f : BoundedContinuousFunction X NNReal) : C(FiniteMeasure X, ℝ) :=
  ⟨fun μ => Real.exp (-(∫x, (f x : ℝ) ∂(μ : Measure X))), by
    let g := f.comp NNReal.toReal isometry_subtype_coe.lipschitz
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction g).neg.rexp⟩

def stripLaplaceAlgebra : Subalgebra ℝ C(FiniteMeasure X, ℝ) :=
  Algebra.adjoin ℝ (Set.range (stripLaplaceObservable (X := X)))

theorem stripLaplaceObservable_separates [HasOuterApproxClosed X] [BorelSpace X] :
    (stripLaplaceAlgebra (X := X)).SeparatesPoints := by
  intro μ ν h
  by_contra H
  apply h
  apply FiniteMeasure.ext_of_forall_lintegral_eq
  intro f
  have hm : stripLaplaceObservable f ∈ stripLaplaceAlgebra (X := X) :=
    Algebra.subset_adjoin ⟨f, rfl⟩
  have he : stripLaplaceObservable f μ = stripLaplaceObservable f ν := by
    by_contra hne
    exact H ⟨stripLaplaceObservable f, ⟨stripLaplaceObservable f, hm, rfl⟩, hne⟩
  have he' := neg_injective (Real.exp_injective he)
  rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f μ,
    ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f ν] at he'
  exact (ENNReal.toReal_eq_toReal_iff'
    (f.lintegral_lt_top_of_nnreal μ).ne (f.lintegral_lt_top_of_nnreal ν).ne).mp he'

theorem stripLaplaceObservable_mul (f g : BoundedContinuousFunction X NNReal) :
    stripLaplaceObservable f * stripLaplaceObservable g = stripLaplaceObservable (f+g) := by
  ext μ
  change Real.exp (-(∫ x, (f x : ℝ) ∂(μ : Measure X))) *
      Real.exp (-(∫ x, (g x : ℝ) ∂(μ : Measure X))) =
      Real.exp (-(∫ x, (((f+g) x : NNReal) : ℝ) ∂(μ : Measure X)))
  rw [← Real.exp_add]
  congr 1
  change _ = -(∫ x, (f x : ℝ) + (g x : ℝ) ∂(μ : Measure X))
  let f' := f.comp NNReal.toReal isometry_subtype_coe.lipschitz
  let g' := g.comp NNReal.toReal isometry_subtype_coe.lipschitz
  change -(∫ x, f' x ∂(μ : Measure X)) + -(∫ x, g' x ∂(μ : Measure X)) =
    -(∫ x, f' x + g' x ∂(μ : Measure X))
  rw [integral_add (f'.integrable _) (g'.integrable _)]
  ring

theorem stripLaplaceObservable_zero :
    stripLaplaceObservable (0 : BoundedContinuousFunction X NNReal) = 1 := by
  ext μ
  change Real.exp (-(∫ _ : X, (0 : ℝ) ∂(μ : Measure X))) = 1
  simp

theorem stripLaplaceAlgebra_eq_span :
    (stripLaplaceAlgebra (X := X)).toSubmodule =
      Submodule.span ℝ (Set.range (stripLaplaceObservable (X := X))) := by
  unfold stripLaplaceAlgebra
  apply Algebra.adjoin_eq_span_of_subset
  intro w hw
  apply Submodule.subset_span
  induction hw using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨0,stripLaplaceObservable_zero⟩
  | mul x y hxc hyc hx hy =>
    obtain ⟨f,rfl⟩ := hx
    obtain ⟨g,rfl⟩ := hy
    exact ⟨f+g,(stripLaplaceObservable_mul _ _).symm⟩

end
end GinibreWall
