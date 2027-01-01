import RobinFluxCancellation
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem bulk_partial_axial (j i : Fin dim) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (z : Point dim) :
    bulkPartial i (fun x : Point dim=>f (x j)) z=if i=j then deriv f (z j) else 0 := by
  let P := EuclideanSpace.proj (𝕜:=ℝ) j
  have h := ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasFDerivAt.comp z P.hasFDerivAt).fderiv
  unfold bulkPartial
  change fderiv ℝ (f ∘ P) z (EuclideanSpace.single i 1)=_
  rw [h]
  change (EuclideanSpace.single i (1:ℝ)) j * deriv f (z j)=_
  by_cases he : i=j
  · subst j
    simp
  · simp [EuclideanSpace.single_apply,he,Ne.symm he]
def axialMultiplier (j : Fin dim) (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f)
    (C : ℝ) (hC : 0≤C) (h0 : ∀ t, |f t|≤C) (h1 : ∀ t, |deriv f t|≤C) : SmoothMultiplier dim where
  f := fun z=>f (z j)
  diff := hf.comp (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff
  C := C
  nonneg := hC
  bound z := h0 (z j)
  gradBound i z := by
    rw [bulk_partial_axial j i hf]
    by_cases he : i=j <;> simp [he,h1,hC]
#print axioms bulk_partial_axial
#print axioms axialMultiplier
end RobinFull
