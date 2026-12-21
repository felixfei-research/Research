import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
Weak directional derivative of an actual Lipschitz probe on an open set.
The global extension is only a proof device.  Integration by parts uses
the pinned Mathlib line-derivative theorem and compactly supported tests.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SharpSteklov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem test_zero_outside_tsupport {φ : E → ℝ} {x : E}
    (hx : x ∉ tsupport φ) : φ x = 0 := by
  by_contra ne
  exact hx (subset_tsupport φ ne)

private theorem lineDeriv_test_zero_outside_tsupport {φ : E → ℝ} {x v : E}
    (hx : x ∉ tsupport φ) : lineDeriv ℝ φ x v = 0 := by
  have hs : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
  have hEq : φ =ᶠ[𝓝 x] (fun _ : E => (0 : ℝ)) := by
    filter_upwards [hs] with y hy
    exact test_zero_outside_tsupport hy
  rw [hEq.lineDeriv_eq]
  simp [lineDeriv]

/-- The genuine line derivative is the weak derivative on the open cell/domain,
even when f is only Lipschitz there. A compactly supported Lipschitz test
includes the usual smooth compactly supported probes. No extension is an
input, and no pointwise derivative across the vertical cut is required. -/
theorem weak_lineDeriv_open_of_lipschitzOn (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : IsOpen D) {f φ : E → ℝ} {K C : ℝ≥0}
    (hf : LipschitzOnWith K f D) (hφ : LipschitzWith C φ)
    (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) (v : E) :
    (∫ x in D, lineDeriv ℝ f x v * φ x ∂μ) =
      -(∫ x in D, f x * lineDeriv ℝ φ x v ∂μ) := by
  obtain ⟨F,hF,hEq⟩ := hf.extend_real
  have hd (x : E) (hx : x ∈ D) : lineDeriv ℝ f x v = lineDeriv ℝ F x v := by
    have heq : f =ᶠ[𝓝 x] F := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact hEq hy
    exact heq.lineDeriv_eq
  calc
    _ = ∫ x in D, lineDeriv ℝ F x v * φ x ∂μ := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      change lineDeriv ℝ f x v * φ x = lineDeriv ℝ F x v * φ x
      rw [hd x hx]
    _ = ∫ x, lineDeriv ℝ F x v * φ x ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [test_zero_outside_tsupport (fun h => hx (hφD h)),mul_zero]
    _ = ∫ x, lineDeriv ℝ φ x (-v) * F x ∂μ := hF.integral_lineDeriv_mul_eq (μ := μ) hφ hφc v
    _ = ∫ x in D, lineDeriv ℝ φ x (-v) * F x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [lineDeriv_test_zero_outside_tsupport (fun h => hx (hφD h)),zero_mul]
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      change lineDeriv ℝ φ x (-v) * F x = -(f x * lineDeriv ℝ φ x v)
      rw [lineDeriv_neg,← hEq hx,neg_mul,mul_comm (lineDeriv ℝ φ x v)]

#print axioms weak_lineDeriv_open_of_lipschitzOn

/-- The square-integrability portion of the weak H¹ probe adapter.
On the actual bounded convex cells, finite volume and the value bound
follow from compactness; they are the only size inputs here. -/
theorem memLp_probe_and_lineDeriv_of_lipschitzOn (μ : Measure E) {D : Set E}
    [IsFiniteMeasure (μ.restrict D)] (hD : IsOpen D) {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f D) (M : ℝ) (hfM : ∀ x ∈ D, ‖f x‖ ≤ M) :
    MemLp f 2 (μ.restrict D) ∧ ∀ v : E, MemLp (fun x => lineDeriv ℝ f x v) 2 (μ.restrict D) := by
  obtain ⟨F,hF,hEq⟩ := hf.extend_real
  have hAE : F =ᵐ[μ.restrict D] f := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hEq hx).symm
  have hLb : MemLp F 2 (μ.restrict D) := by
    apply MemLp.of_bound hF.continuous.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [← hEq hx]
    exact hfM x hx
  refine ⟨(memLp_congr_ae hAE).1 hLb,?_⟩
  intro v
  have hAD : (fun x => lineDeriv ℝ F x v) =ᵐ[μ.restrict D]
      (fun x => lineDeriv ℝ f x v) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hN : F =ᶠ[𝓝 x] f := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact (hEq hy).symm
    exact hN.lineDeriv_eq
  apply (memLp_congr_ae hAD).1
  exact MemLp.of_bound (aestronglyMeasurable_lineDeriv (𝕜 := ℝ) (v := v) hF.continuous (μ.restrict D))
    (K * ‖v‖) (Eventually.of_forall fun _ => norm_lineDeriv_le_of_lipschitz ℝ (v := v) hF)

#print axioms memLp_probe_and_lineDeriv_of_lipschitzOn

end SharpSteklov
