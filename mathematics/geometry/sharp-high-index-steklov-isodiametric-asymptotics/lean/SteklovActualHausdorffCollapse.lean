import SteklovActualThinMaxArea
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
The genuine Hausdorff distance of the actual normalized body to
its diameter segment, compared with its actual maximum vertical
width. This is geometric only: it converts uniform thinness into
literal Hausdorff collapse but does not assert that saturation
forces thinness.
-/
noncomputable section
open Set Metric Filter
open scoped Topology ENNReal
namespace SharpSteklov

def actualDiameterSegment : Set Plane := (fun x : ℝ => planeCart x 0) '' Icc 0 1

private theorem left_mem_actualDiameterSegment : planeCart 0 0 ∈ actualDiameterSegment :=
  ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩

private theorem actualDiameterSegment_nonempty : actualDiameterSegment.Nonempty :=
  ⟨_,left_mem_actualDiameterSegment⟩

theorem actualDiameterSegment_subset (K : DiameterAlignedBody) :
    actualDiameterSegment ⊆ K.carrier := by
  rintro _ ⟨x,hx,rfl⟩
  exact K.segment_mem hx

private theorem planeCart_dist_to_level_zero (x y : ℝ) :
    dist (planeCart x y) (planeCart x 0) = |y| := by
  have h := planeCart_dist_sq x y x 0
  rw [sub_self,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at h
  apply (pow_left_inj₀ dist_nonneg (abs_nonneg y) (by decide : (2 : ℕ) ≠ 0)).mp
  simpa only [sq_abs] using h

private theorem infDist_actualDiameterSegment {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    infDist (planeCart x y) actualDiameterSegment = |y| := by
  refine le_antisymm ?_ ((le_infDist actualDiameterSegment_nonempty).2 ?_)
  · rw [← planeCart_dist_to_level_zero x y]
    exact infDist_le_dist_of_mem ⟨x,hx,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    simpa only [NNReal.coe_one,one_mul,planeCart_y,Real.dist_eq,sub_zero] using
      euclideanY_lipschitz.dist_le_mul (planeCart x y) (planeCart u 0)

namespace DiameterAlignedBody

private theorem actual_horiz_projection_dist_le_width
    (K : DiameterAlignedBody) {z : Plane} (hz : z ∈ K.carrier) :
    dist z (planeCart (euclideanX z) 0) ≤ K.width (euclideanX z) := by
  let x := euclideanX z
  let y := euclideanY z
  have hx := K.x_mem_unit hz
  have hy : y ∈ K.verticalSection x := by
    change planeCart (euclideanX z) (euclideanY z) ∈ K.carrier
    rwa [planeCart_reconstruct]
  have hZero : (0 : ℝ) ∈ K.verticalSection x := K.segment_mem hx
  have hCart : z=planeCart x y := (planeCart_reconstruct z).symm
  change dist z (planeCart x 0) ≤ K.width x
  rw [hCart,planeCart_dist_to_level_zero,width]
  exact abs_le.mpr ⟨by linarith [K.floor_le hy,K.le_roof hZero],
    by linarith [K.le_roof hy,K.floor_le hZero]⟩

theorem actual_hausdorff_to_diameter_segment_le_max_width (K : DiameterAlignedBody) :
    hausdorffDist K.carrier actualDiameterSegment ≤ K.actualMaximumWidth := by
  have hN : 0 ≤ K.actualMaximumWidth := by
    obtain ⟨q,hq,hEq,hP,hMax⟩ := K.actualMaximumWidth_attained
    rwa [hEq]
  apply hausdorffDist_le_of_mem_dist hN
  · intro z hz
    have hx := K.x_mem_unit hz
    exact ⟨planeCart (euclideanX z) 0,⟨_,hx,rfl⟩,
      (K.actual_horiz_projection_dist_le_width hz).trans (K.width_le_actualMaximumWidth hx)⟩
  · intro z hz
    exact ⟨z,actualDiameterSegment_subset K hz,by simpa only [dist_self] using hN⟩

theorem actual_max_width_le_twice_hausdorff_to_diameter_segment (K : DiameterAlignedBody) :
    K.actualMaximumWidth ≤ 2*hausdorffDist K.carrier actualDiameterSegment := by
  obtain ⟨x,hx,hX,_,_⟩ := K.actualMaximumWidth_attained
  have hf := hausdorffEdist_ne_top_of_nonempty_of_bounded
    (show K.carrier.Nonempty from ⟨_,K.left_point⟩) actualDiameterSegment_nonempty
    K.compact.isBounded (K.compact.isBounded.subset (actualDiameterSegment_subset K))
  have hR := infDist_le_hausdorffDist_of_mem
    (show planeCart x (K.roof x) ∈ K.carrier from K.roof_mem hx) hf
  have hF := infDist_le_hausdorffDist_of_mem
    (show planeCart x (K.floor x) ∈ K.carrier from K.floor_mem hx) hf
  rw [infDist_actualDiameterSegment hx] at hR hF
  rw [hX,width]
  linarith only [hR,hF,le_abs_self (K.roof x),neg_le_abs (K.floor x)]

theorem actual_convex_thin_iff_hausdorff_collapse (K : ℕ → DiameterAlignedBody) :
    (∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d) ↔
    Tendsto (fun n : ℕ => hausdorffDist (K n).carrier actualDiameterSegment) atTop (𝓝 0) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [h (ε/2) (div_pos hε (by norm_num))] with n hn
    obtain ⟨q,hq,hEq,_,_⟩ := (K n).actualMaximumWidth_attained
    have hMax : (K n).actualMaximumWidth ≤ ε/2 := by rw [hEq]; exact hn q hq
    have hN : 0 ≤ hausdorffDist (K n).carrier actualDiameterSegment := hausdorffDist_nonneg
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hN]
    exact ((K n).actual_hausdorff_to_diameter_segment_le_max_width.trans hMax).trans_lt (by linarith)
  · intro h d hd
    filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ)<d/2 from div_pos hd (by norm_num)))] with n hn
    intro x hx
    have hn' : hausdorffDist (K n).carrier actualDiameterSegment < d/2 := Set.mem_Iio.mp hn
    have hw := ((K n).width_le_actualMaximumWidth hx).trans
      (K n).actual_max_width_le_twice_hausdorff_to_diameter_segment
    exact hw.trans (by linarith only [hn'])

#print axioms actual_convex_thin_iff_hausdorff_collapse
end DiameterAlignedBody
end SharpSteklov
