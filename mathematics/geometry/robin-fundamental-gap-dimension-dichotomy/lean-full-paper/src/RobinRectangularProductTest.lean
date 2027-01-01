import RobinConvexColumnPhysical
import RobinLocalScalarPrimitive
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1050000
def planarProductTest (g η : ℝ→ℝ) (z : Point 2) :=g (euclideanX z)*η (euclideanY z)
theorem planar_product_smooth {g η : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (planarProductTest g η) := by
  exact (hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff).mul
    (hη.comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff)
theorem planar_product_support {g η : ℝ→ℝ} :
    tsupport (planarProductTest g η)⊆euclideanCoordinates ⁻¹' (tsupport g×ˢtsupport η) := by
  apply closure_minimal _ ((isClosed_closure.prod isClosed_closure).preimage robinPlaneCLE.continuous)
  intro z hz
  change (euclideanX z∈tsupport g ∧ euclideanY z∈tsupport η)
  have h : g (euclideanX z)*η (euclideanY z)≠0:=hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩
theorem planar_product_compact {g η : ℝ→ℝ} (hg : HasCompactSupport g) (hη : HasCompactSupport η) :
    HasCompactSupport (planarProductTest g η) :=
by
  apply HasCompactSupport.of_support_subset_isCompact (K:=robinPlaneCLE ⁻¹' (tsupport g×ˢtsupport η))
    (robinPlaneCLE.toHomeomorph.isCompact_preimage.2 (hg.isCompact.prod hη.isCompact))
  exact (subset_tsupport _).trans planar_product_support
theorem planar_product_partial_x {g η : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (hη : ContDiff ℝ ∞ η) (z : Point 2) :
    bulkPartial 0 (planarProductTest g η) z=deriv g (euclideanX z)*η (euclideanY z) := by
  let G:=fun z : Point 2=>g (euclideanX z)
  let E:=fun z : Point 2=>η (euclideanY z)
  have hG : ContDiff ℝ 1 G := (hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff).of_le (by simp)
  have hE : ContDiff ℝ 1 E := (hη.comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff).of_le (by simp)
  have h0 : bulkPartial 0 G z=deriv g (euclideanX z):=by
    exact (aligned_axial_partial (hg.of_le (by simp)) z 0).trans (by simp)
  have h1 : bulkPartial 0 E z=0:=by
    unfold E bulkPartial
    have H:=(hη.differentiable (by simp) (euclideanY z)).hasFDerivAt.comp z
      (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).hasFDerivAt
    change fderiv ℝ (η∘euclideanY) z (EuclideanSpace.single 0 1)=0
    rw [H.fderiv]
    simp [EuclideanSpace.proj,EuclideanSpace.single_apply,ContinuousLinearMap.comp_apply]
  change bulkPartial 0 (fun z=>G z*E z) z=_
  rw [bulk_partial_product hG hE,h0,h1]
  simp [G,E]
theorem planar_product_inside {K : Region 2} {g η : ℝ→ℝ} {I J : Set ℝ}
    (hg : tsupport g⊆I) (hη : tsupport η⊆J)
    (h : ∀ x∈I,∀ y∈J,planeCart x y∈K.carrier) :
    tsupport (planarProductTest g η)⊆K.carrier := by
  intro z hz
  have H:=planar_product_support hz
  have hx : euclideanX z∈tsupport g:=H.1
  have hy : euclideanY z∈tsupport η:=H.2
  rw [←planeCart_reconstruct z]
  exact h _ (hg hx) _ (hη hy)
#print axioms planar_product_smooth
#print axioms planar_product_support
#print axioms planar_product_compact
#print axioms planar_product_partial_x
#print axioms planar_product_inside
end RobinFull
