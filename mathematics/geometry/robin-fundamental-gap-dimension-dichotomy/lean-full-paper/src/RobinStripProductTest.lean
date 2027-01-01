import RobinStripShear
import RobinRectangularProductTest
import RobinAlignedVerticalGreen
import RobinPlanarSliceTestSupport
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def stripProductTest (a b:ℝ) (g η:ℝ→ℝ) (z:Point 2):=
  g (euclideanX z)*η (euclideanY z-(a*euclideanX z+b))
theorem strip_product_smooth (a b:ℝ) {g η:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hη:ContDiff ℝ ∞ η):
    ContDiff ℝ ∞ (stripProductTest a b g η):=by
  have hX:ContDiff ℝ ∞ euclideanX:=(EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  have hY:ContDiff ℝ ∞ euclideanY:=(EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  exact (hg.comp hX).mul (hη.comp (hY.sub ((contDiff_const.mul hX).add contDiff_const)))
theorem strip_product_support (a b:ℝ) {g η:ℝ→ℝ} :
    tsupport (stripProductTest a b g η)⊆(stripCoordinates a b) '' (tsupport g×ˢtsupport η) := by
  let C:=stripCoordinates a b
  have hE:(C '' (tsupport g×ˢtsupport η))={z|euclideanX z∈tsupport g∧euclideanY z-(a*euclideanX z+b)∈tsupport η}:=by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      change euclideanX (stripCoordinates a b (x,y))∈tsupport g ∧ _
      rw [strip_coordinates_apply,planeCart_x]
      exact ⟨hx,by simp [planeCart_y,planeCart_x];convert hy using 1⟩
    · intro hz
      exact ⟨(euclideanX z,euclideanY z-(a*euclideanX z+b)),hz,by
        rw [strip_coordinates_apply]
        convert planeCart_reconstruct z using 2 <;> ring⟩
  rw [hE]
  apply closure_minimal
  · intro z hz
    have H:stripProductTest a b g η z≠0:=hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul H),subset_tsupport _ (right_ne_zero_of_mul H)⟩
  · exact (isClosed_closure.preimage euclideanX_lipschitz.continuous).inter
      (isClosed_closure.preimage (euclideanY_lipschitz.continuous.sub ((continuous_const.mul euclideanX_lipschitz.continuous).add continuous_const)))
theorem strip_product_compact (a b:ℝ) {g η:ℝ→ℝ} (hg:HasCompactSupport g) (hη:HasCompactSupport η):
    HasCompactSupport (stripProductTest a b g η):=by
  have hC:Continuous (stripCoordinates a b):=robinPlaneCLE.symm.continuous.comp (strip_shear_continuous a b)
  exact HasCompactSupport.of_support_subset_isCompact ((hg.isCompact.prod hη.isCompact).image hC)
    ((subset_tsupport _).trans (strip_product_support a b))
theorem strip_product_inside (J:Set ℝ) (a b:ℝ) {g η:ℝ→ℝ}
    (hg:tsupport g⊆J) (hη:tsupport η⊆Ioo (0:ℝ) 1):
    tsupport (stripProductTest a b g η)⊆limitStrip J a b := by
  intro z hz
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩:=strip_product_support a b hz
  exact (strip_coordinates_mem J a b x y).2 ⟨hg hx,hη hy⟩
theorem strip_product_partials (a b:ℝ) {g η:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hη:ContDiff ℝ ∞ η) (z:Point 2):
    bulkPartial 0 (stripProductTest a b g η) z=
      deriv g (euclideanX z)*η (euclideanY z-(a*euclideanX z+b))-
        a*g (euclideanX z)*deriv η (euclideanY z-(a*euclideanX z+b)) ∧
    bulkPartial 1 (stripProductTest a b g η) z=
      g (euclideanX z)*deriv η (euclideanY z-(a*euclideanX z+b)) := by
  let x:=euclideanX z
  let y:=euclideanY z
  let φ:=stripProductTest a b g η
  have hφ:ContDiff ℝ 1 φ:=(strip_product_smooth a b hg hη).of_le (by simp)
  have hX:HasDerivAt (fun t=>y-(a*t+b)) (-a) x:=by
    simpa using (hasDerivAt_const x y).sub (((hasDerivAt_id x).const_mul a).add_const b)
  have hY:HasDerivAt (fun t=>t-(a*x+b)) 1 y:=by simpa using (hasDerivAt_id y).sub_const (a*x+b)
  have hG:HasDerivAt g (deriv g x) x:=(hg.differentiable (by simp) x).hasDerivAt
  have hηx:HasDerivAt η (deriv η (y-(a*x+b))) (y-(a*x+b)):=(hη.differentiable (by simp) _).hasDerivAt
  constructor
  · have H:HasDerivAt (fun t=>φ (planeCart t y)) (deriv g x*η (y-(a*x+b))-a*g x*deriv η (y-(a*x+b))) x:=by
      convert hG.mul (hηx.comp x hX) using 1
      <;> simp [φ,stripProductTest,planeCart_x,planeCart_y,Function.comp_def] <;> ring
    have h:= (planar_horizontal_lineDeriv hφ x y).deriv
    rw [H.deriv] at h
    rw [←planeCart_reconstruct z]
    simpa only [planeCart_x,planeCart_y] using h.symm
  · have H:HasDerivAt (fun t=>φ (planeCart x t)) (g x*deriv η (y-(a*x+b))) y:=by
      convert (hηx.comp y hY).const_mul (g x) using 1
      <;> simp [φ,stripProductTest,planeCart_x,planeCart_y,Function.comp_def] <;> ring
    have h:=(planar_vertical_lineDeriv hφ x y).deriv
    rw [H.deriv] at h
    rw [(hφ.differentiable (by norm_num) (planeCart x y)).lineDeriv_eq_fderiv] at h
    have he:planeCart 0 1=EuclideanSpace.single (1:Fin 2) (1:ℝ):=by ext i;fin_cases i <;> simp [planeCart,euclideanCoordinates,EuclideanSpace.single_apply]
    rw [he] at h
    rw [←planeCart_reconstruct z]
    simpa only [planeCart_x,planeCart_y,bulkPartial] using h.symm
#print axioms strip_product_smooth
#print axioms strip_product_support
#print axioms strip_product_compact
#print axioms strip_product_inside
#print axioms strip_product_partials
end RobinFull
