import RobinPlanarFlatLimit
import RobinSliceMuConvex
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
def alignedMaxWidthPoint (K : DiameterAlignedBody) : ℝ:=K.positive_max_width.choose
def alignedThickness (K : DiameterAlignedBody) : ℝ:=K.width (alignedMaxWidthPoint K)
theorem aligned_thickness_spec (K : DiameterAlignedBody) :
    alignedMaxWidthPoint K∈Ioo (0:ℝ) 1 ∧ 0<alignedThickness K ∧
    ∀ x∈Icc (0:ℝ) 1,K.width x≤alignedThickness K := by
  obtain ⟨hx,he,hM⟩:=K.positive_max_width.choose_spec
  change alignedMaxWidthPoint K∈Icc (0:ℝ) 1 at hx
  change 0<alignedThickness K at he
  refine ⟨⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he,hM⟩
  · intro H
    unfold alignedThickness at he
    rw [←H,K.width_endpoints.1] at he
    exact (lt_irrefl _) he
  · intro H
    unfold alignedThickness at he
    rw [H,K.width_endpoints.2] at he
    exact (lt_irrefl _) he
theorem aligned_thickness_le_one (K : DiameterAlignedBody) : alignedThickness K≤1 := by
  let x:=alignedMaxWidthPoint K
  have hx := (aligned_thickness_spec K).1
  have H:=K.diam_dist_bound (K.roof_mem ⟨hx.1.le,hx.2.le⟩) (K.floor_mem ⟨hx.1.le,hx.2.le⟩)
  have h2:=(sq_le_sq₀ dist_nonneg zero_le_one).mpr H
  rw [planeCart_dist_sq,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add] at h2
  change K.roof x-K.floor x≤1
  have hp:= (aligned_width_positive K hx).le
  exact (sq_le_sq₀ (sub_nonneg.mpr hp) zero_le_one).mp h2
theorem aligned_vertical_abs_le_thickness (K : DiameterAlignedBody) {z : Point 2} (hz : z∈K.carrier) :
    |euclideanY z|≤alignedThickness K := by
  have hx:=K.x_mem_unit hz
  have hy : planeCart (euclideanX z) (euclideanY z)∈K.carrier:=by simpa only [planeCart_reconstruct] using hz
  have H : euclideanY z∈K.verticalSection (euclideanX z):=hy
  rw [K.verticalSection_eq_Icc hx] at H
  have Hm:=(aligned_thickness_spec K).2.2 _ hx
  unfold DiameterAlignedBody.width at Hm
  have hR:=K.roof_nonnegative hx
  have hF:=K.floor_nonpositive hx
  exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
theorem aligned_width_trim_bound (K : DiameterAlignedBody) {e x : ℝ} (he : 0<e) (hx : x∈Icc e (1-e)) :
    e*alignedThickness K≤K.width x := by
  exact nonnegative_concave_height_from_chords K.width_concave K.width_endpoints.1 K.width_endpoints.2
    (aligned_thickness_spec K).2.1.le he hx ⟨(aligned_thickness_spec K).1.1.le,(aligned_thickness_spec K).1.2.le⟩
theorem aligned_width_min_bound (K : DiameterAlignedBody) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    min x (1-x)*alignedThickness K≤K.width x :=
  aligned_width_trim_bound K (lt_min hx.1 (sub_pos.mpr hx.2))
    ⟨min_le_left _ _,by linarith [min_le_right x (1-x)]⟩
theorem aligned_thickness_tendsto_flat (K : ℕ→DiameterAlignedBody) (L : Set (Point 2))
    (hL : IsCompact L) (hLn : L.Nonempty) (hFlat : ∀ z∈L,euclideanY z=0)
    (h : Tendsto (fun n=>hausdorffDist (K n).carrier L) atTop (𝓝 0)) :
    Tendsto (fun n=>alignedThickness (K n)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>(aligned_thickness_spec (K n)).2.1.le) _ (by simpa using h.const_mul (2:ℝ))
  intro n
  let x:=alignedMaxWidthPoint (K n)
  have hx:=(aligned_thickness_spec (K n)).1
  have hR:=(K n).roof_mem ⟨hx.1.le,hx.2.le⟩
  have hF:=(K n).floor_mem ⟨hx.1.le,hx.2.le⟩
  have Hfin:=hausdorffEdist_ne_top_of_nonempty_of_bounded ⟨_,(K n).left_point⟩ hLn (K n).compact.isBounded hL.isBounded
  have Hb (z : Point 2) (hz : z∈(K n).carrier) : |euclideanY z|≤hausdorffDist (K n).carrier L := by
    by_contra hn
    obtain ⟨p,hp,hDist⟩:=exists_dist_lt_of_hausdorffDist_lt hz (lt_of_not_ge hn) Hfin
    have H:=euclideanY_lipschitz.dist_le_mul z p
    rw [Real.dist_eq,hFlat p hp,sub_zero,NNReal.coe_one,one_mul] at H
    linarith
  change (K n).roof x-(K n).floor x≤2*hausdorffDist (K n).carrier L
  have HR:=Hb _ hR
  have HF:=Hb _ hF
  change |(K n).roof x|≤_ at HR
  change |(K n).floor x|≤_ at HF
  linarith [le_abs_self ((K n).roof x),neg_le_abs ((K n).floor x)]
#print axioms aligned_thickness_spec
#print axioms aligned_thickness_le_one
#print axioms aligned_vertical_abs_le_thickness
#print axioms aligned_width_trim_bound
#print axioms aligned_width_min_bound
#print axioms aligned_thickness_tendsto_flat
end RobinFull
