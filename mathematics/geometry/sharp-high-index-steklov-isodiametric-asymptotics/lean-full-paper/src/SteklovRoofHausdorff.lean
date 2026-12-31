import SteklovGraphLengthBounds
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_roof_hausdorff_one_side (K L : DiameterAlignedBody) {e δ x : ℝ}
    (he : 0<e) (hδ : 0<δ) (hδe : δ≤e/2) (hx : x∈Icc e (1-e))
    (hD : hausdorffDist K.carrier L.carrier<δ) :
    K.roof x-L.roof x < (1+4/e)*δ := by
  have hX : x∈Icc (0:ℝ) 1:=⟨he.le.trans hx.1,hx.2.trans (by linarith)⟩
  have hFin:=hausdorffEdist_ne_top_of_nonempty_of_bounded
    (show K.carrier.Nonempty from ⟨_,K.left_point⟩) (show L.carrier.Nonempty from ⟨_,L.left_point⟩)
    K.compact.isBounded L.compact.isBounded
  obtain ⟨q,hq,hd⟩:=exists_dist_lt_of_hausdorffDist_lt (show planeCart x (K.roof x)∈K.carrier from K.roof_mem hX) hD hFin
  have hQX : |x-euclideanX q|<δ := by
    have H := euclideanX_lipschitz.dist_le_mul (planeCart x (K.roof x)) q
    rw [NNReal.coe_one,one_mul,planeCart_x,Real.dist_eq] at H
    exact H.trans_lt hd
  have hQY : |K.roof x-euclideanY q|<δ := by
    have H := euclideanY_lipschitz.dist_le_mul (planeCart x (K.roof x)) q
    rw [NNReal.coe_one,one_mul,planeCart_y,Real.dist_eq] at H
    exact H.trans_lt hd
  have hQ : euclideanX q∈Icc (e/2) (1-e/2) := by
    have H:=abs_lt.mp hQX
    exact ⟨by linarith [hx.1,H.2],by linarith [hx.2,H.1]⟩
  have hX2 : x∈Icc (e/2) (1-e/2):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hLip:=steklov_roof_trim_lip L (show 0<e/2 by positivity)
  have hR:=hLip.dist_le_mul (euclideanX q) hQ x hX2
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity),show 2/(e/2)=4/e by ring,
    abs_sub_comm (euclideanX q) x] at hR
  have hV : euclideanY q≤L.roof (euclideanX q) := L.le_roof (by change planeCart (euclideanX q) (euclideanY q)∈L.carrier; rwa [planeCart_reconstruct])
  have H := (mul_lt_mul_of_pos_left hQX (div_pos (by norm_num : (0:ℝ)<4) he))
  have HR := (le_abs_self (L.roof (euclideanX q)-L.roof x)).trans hR
  have HY := (le_abs_self (K.roof x-euclideanY q)).trans_lt hQY
  nlinarith only [H,HR,HY,hV]

theorem steklov_roof_hausdorff_uniform (K L : DiameterAlignedBody) {e δ : ℝ}
    (he : 0<e) (hδ : 0<δ) (hδe : δ≤e/2)
    (hD : hausdorffDist K.carrier L.carrier<δ) :
    ∀ x∈Icc e (1-e),|K.roof x-L.roof x|<(1+4/e)*δ := by
  intro x hx
  have H:=steklov_roof_hausdorff_one_side K L he hδ hδe hx hD
  have H':=steklov_roof_hausdorff_one_side L K he hδ hδe hx (by rwa [hausdorffDist_comm])
  exact abs_lt.mpr ⟨by linarith only [H'],H⟩

theorem steklov_roof_hausdorff_tendsto (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {x : ℝ} (hx : x∈Ioo 0 1) :
    Tendsto (fun n=>(K n).roof x) atTop (𝓝 (L.roof x)) := by
  let e:=min x (1-x)/2
  have he : 0<e:=div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hX : x∈Icc e (1-e) := by
    have H:=min_le_left x (1-x);have H':=min_le_right x (1-x)
    exact ⟨by dsimp [e];linarith [hx.1],by dsimp [e];linarith [hx.2]⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ:=min (e/2) (ε/(1+4/e))
  have hC : 0<1+4/e:=by positivity
  have hδ : 0<δ:=lt_min (by positivity) (div_pos hε hC)
  have H:=Metric.tendsto_nhds.1 hD δ hδ
  filter_upwards [H] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] at hn
  have HU:=steklov_roof_hausdorff_uniform (K n) L he hδ (min_le_left _ _) hn x hX
  rw [Real.dist_eq]
  refine HU.trans_le ?_
  exact (le_div_iff₀' hC).mp (min_le_right _ _)

theorem steklov_mirrored_hausdorff_tendsto (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    Tendsto (fun n=>hausdorffDist (K n).actualMirroredBody.carrier L.actualMirroredBody.carrier) atTop (𝓝 0) := by
  convert hD using 1
  ext n
  exact hausdorffDist_image actualDiameterMirror.isometry
#print axioms steklov_roof_hausdorff_uniform
#print axioms steklov_roof_hausdorff_tendsto
#print axioms steklov_mirrored_hausdorff_tendsto
end SharpSteklov
