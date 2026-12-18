/-
The proof of `local_mollifier_derivative` adapts the dominated differentiation
argument of `HasCompactSupport.hasFDerivAt_convolution_right` in Mathlib's
`Mathlib/Analysis/Convolution.lean` to a locally finite measure and a single kernel.
The original notice for that adapted argument follows.

Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn

See LICENSE-APACHE for that adapted material.
-/
import MuellerTrial
import Mathlib.Analysis.Convolution
open Set MeasureTheory Filter Metric ContinuousLinearMap
open scoped Topology Pointwise Convolution
namespace MuellerPair

section
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

noncomputable def localMollification (ν : Measure (Euc d)) (φ : Euc d→F) (x : Euc d) : F :=
  ∫ z,φ (x-z) ∂ν

theorem local_mollifier_derivative (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {φ : Euc d→F} (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (x : Euc d) :
    HasFDerivAt (localMollification ν φ) (localMollification ν (fderiv ℝ φ) x) x := by
  let D := fderiv ℝ φ
  have hDc : HasCompactSupport D := hφc.fderiv ℝ
  have hD : Continuous D := hφ.continuous_fderiv le_rfl
  let K := -(tsupport D)+closedBall x 1
  have hK : IsCompact K := hDc.isCompact.neg.add (isCompact_closedBall _ _)
  let C := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Euc d→L[ℝ] F) →L[ℝ] (Euc d→L[ℝ] F))‖ * (⨆ z,‖D z‖)
  have hki : Integrable (K.indicator (fun _=>C)) ν :=
    (integrable_indicator_iff hK.measurableSet).2
      ((locallyIntegrable_const C).integrableOn_isCompact hK)
  have hφi : Integrable (fun z => φ (x-z)) ν := by
    have hx := hφc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
      (locallyIntegrable_const (1:ℝ)) hφ.continuous x (μ:=ν)
    simpa [MeasureTheory.ConvolutionExistsAt,ContinuousLinearMap.lsmul_apply] using hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=fun x z => φ (x-z))
    (F':=fun x z => D (x-z)) (bound:=K.indicator (fun _=>C)) (ε:=1) (by norm_num)
    (Eventually.of_forall (fun y => (hφ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    hφi (hD.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_ hki ?_
  · refine Eventually.of_forall (fun z y hy => ?_)
    have h := hDc.convolution_integrand_bound_right_of_subset
      (f:=fun _ : Euc d => (1:ℝ)) (t:=z) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Euc d→L[ℝ] F) →L[ℝ] (Euc d→L[ℝ] F)) hD
      hy (show -(tsupport D)+ball x 1 ⊆ K from add_subset_add Subset.rfl ball_subset_closedBall)
    simpa [C,ContinuousLinearMap.lsmul_apply] using h
  · refine Eventually.of_forall (fun z y _ => ?_)
    have he : HasFDerivAt (fun a : Euc d => a-z) (ContinuousLinearMap.id ℝ (Euc d)) y := by
      simpa using (hasFDerivAt_id y).sub_const z
    exact (by simpa only [D,Function.comp_apply,ContinuousLinearMap.comp_id] using
      ((hφ.differentiable le_rfl (y-z)).hasFDerivAt.comp y he))

theorem local_mollifier_fderiv_twice (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {φ : Euc d→F} (hφc : HasCompactSupport φ) (hφ : ContDiff ℝ 2 φ) (x : Euc d) :
    fderiv ℝ (fderiv ℝ (localMollification ν φ)) x =
      localMollification ν (fderiv ℝ (fderiv ℝ φ)) x := by
  rw [show fderiv ℝ (localMollification ν φ) = localMollification ν (fderiv ℝ φ) from
      funext (fun y => (local_mollifier_derivative ν hφc (hφ.of_le (by norm_num)) y).fderiv)]
  exact (local_mollifier_derivative ν (hφc.fderiv ℝ)
    (hφ.fderiv_right (by norm_num)) x).fderiv

end
end MuellerPair
