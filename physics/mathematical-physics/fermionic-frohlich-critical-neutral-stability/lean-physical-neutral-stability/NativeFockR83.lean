import NativeFockR82
import NeutralFrohlichActualL2SliceC1

/-! A compact physical marginal is genuinely C¹, by the actual L²
slice derivative and pairing with the indicator of its compact
projection (not an assumed differentiation under the integral). -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit

section Marginal
variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [IsFiniteMeasureOnCompacts μ]

theorem actual_compact_marginal_smooth (F : U × V → ℝ) (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ContDiff ℝ 1 (fun x : U => ∫ y, F (x,y) ∂μ) ∧
    HasCompactSupport (fun x : U => ∫ y, F (x,y) ∂μ) ∧
    ∀ x u, fderiv ℝ (fun x : U => ∫ y, F (x,y) ∂μ) x u =
      ∫ y, fderiv ℝ F (x,y) (u,0) ∂μ := by
  let K := jointSupportProjection F
  have hK : IsCompact K := jointSupportProjection_compact F hc
  have he : MemLp (K.indicator (fun _ : V => (1:ℝ))) 2 μ :=
    memLp_indicator_const 2 hK.measurableSet 1 (Or.inr hK.measure_ne_top)
  let w := he.toLp _
  let A : Lp ℝ 2 μ →L[ℝ] ℝ := innerSL ℝ w
  let g := jointSliceL2 (μ:=μ) F hF.continuous hc
  have hg : ContDiff ℝ 1 g := jointSliceL2_contDiff (μ:=μ) F hF hc
  have hEq : (fun x : U => ∫ y, F (x,y) ∂μ) = A ∘ g := by
    funext x
    change _ = inner ℝ w (g x)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he.coeFn_toLp,(joint_slice_memLp (μ:=μ) F hF.continuous hc x).coeFn_toLp] with y hy hz
    change (w : V→ℝ) y = _ at hy
    change (g x : V→ℝ) y = _ at hz
    rw [hy,hz]
    by_cases h : y ∈ K
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h,(joint_support_outside F x y h).1]
  refine ⟨hEq.symm ▸ A.contDiff.comp hg,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
    intro x hx
    by_contra h
    apply hx
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun y => by
      by_contra hn
      exact h ⟨(x,y),subset_tsupport _ hn,rfl⟩
  · intro x u
    rw [hEq]
    have hd := A.hasFDerivAt.comp x (jointSliceL2_hasFDerivAt (μ:=μ) F hF hc x)
    rw [hd.fderiv,ContinuousLinearMap.comp_apply]
    change inner ℝ w (jointDerivativeCLM (μ:=μ) F hF hc x u) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he.coeFn_toLp,jointDerivativeCLM_ae (μ:=μ) F hF hc x u] with y hy hz
    change (w:V→ℝ) y = _ at hy
    rw [hy,hz]
    by_cases h : y∈K
    · simp [indicator_of_mem h,jointPartial]
    · simp [indicator_of_notMem h,jointPartial,(joint_support_outside F x y h).2]

end Marginal
end NeutralFrohlichFock
