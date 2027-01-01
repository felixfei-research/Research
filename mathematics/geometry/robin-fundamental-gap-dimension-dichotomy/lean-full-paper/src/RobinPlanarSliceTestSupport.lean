import RobinRectangularProductTest
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem planar_horizontal_lineDeriv {φ : Point 2→ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun t=>φ (planeCart t y)) (bulkPartial 0 φ (planeCart x y)) x := by
  have H (t : ℝ):planeCart t y=t•planeCart 1 0+y•planeCart 0 1:=by ext i;fin_cases i <;> simp [planeCart,PiLp.smul_apply]
  have hD : HasDerivAt (fun t=>planeCart t y) (planeCart 1 0) x := by
    simp_rw [H]
    simpa using ((hasDerivAt_id x).smul_const (planeCart 1 0)).add_const (y•planeCart 0 1)
  have H' := (hφ.differentiable (by norm_num) (planeCart x y)).hasFDerivAt.comp_hasDerivAt x hD
  convert H' using 1
  unfold bulkPartial
  congr 1
  ext i
  fin_cases i <;> simp [planeCart,EuclideanSpace.single_apply]
theorem planar_horizontal_slice_smooth {φ : Point 2→ℝ} (hφ : ContDiff ℝ ∞ φ) (y : ℝ) :
    ContDiff ℝ ∞ (fun x=>φ (planeCart x y)) := by
  have H : (fun x=>planeCart x y)=fun x=>x•planeCart 1 0+y•planeCart 0 1:=by
    funext x;ext i;fin_cases i <;> simp [planeCart,PiLp.smul_apply]
  rw [show (fun x=>φ (planeCart x y))=φ∘(fun x=>planeCart x y) from rfl,H]
  exact hφ.comp ((contDiff_id.smul contDiff_const).add contDiff_const)
theorem planar_horizontal_slice_support {φ : Point 2→ℝ} (hφc : HasCompactSupport φ) (y : ℝ) :
    tsupport (fun x=>φ (planeCart x y))⊆euclideanX '' tsupport φ := by
  apply closure_minimal _ (hφc.isCompact.image euclideanX_lipschitz.continuous).isClosed
  intro x hx
  exact ⟨planeCart x y,subset_tsupport _ (show planeCart x y∈Function.support φ from hx),rfl⟩
theorem planar_horizontal_slice_compact {φ : Point 2→ℝ} (hφc : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (fun x=>φ (planeCart x y)) :=
  HasCompactSupport.of_support_subset_isCompact (hφc.isCompact.image euclideanX_lipschitz.continuous)
    ((subset_tsupport _).trans (planar_horizontal_slice_support hφc y))
theorem planar_slice_test_support_x {K : Region 2} {I : Set ℝ} {φ : Point 2→ℝ} (hφc : HasCompactSupport φ)
    (hS : tsupport φ⊆K.carrier ∩ euclideanX ⁻¹' I) (y : ℝ) :
    tsupport (fun x=>φ (planeCart x y))⊆I := by
  intro x hx
  obtain ⟨z,hz,rfl⟩:=planar_horizontal_slice_support hφc y hx
  exact (hS hz).2
#print axioms planar_horizontal_lineDeriv
#print axioms planar_horizontal_slice_smooth
#print axioms planar_horizontal_slice_support
#print axioms planar_horizontal_slice_compact
#print axioms planar_slice_test_support_x
end RobinFull
