import SteklovNondegenerateAligned
import SteklovActualDiameterNormalization
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 2500000

theorem steklov_body_hausdorff_finite (K L : ActualPlanarConvexBody) :
    EMetric.hausdorffEdist K.carrier L.carrier≠⊤ :=
  hausdorffEdist_ne_top_of_nonempty_of_bounded (K.solid.mono interior_subset)
    (L.solid.mono interior_subset) K.compact.isBounded L.compact.isBounded

theorem steklov_body_diam_one_side (K L : ActualPlanarConvexBody) {δ : ℝ}
    (hD : hausdorffDist K.carrier L.carrier<δ) :
    diam K.carrier < diam L.carrier+2*δ := by
  obtain ⟨p,hp,q,hq,hpq⟩:=K.actual_diameter_attained
  obtain ⟨x,hx,hpx⟩:=exists_dist_lt_of_hausdorffDist_lt hp hD (steklov_body_hausdorff_finite K L)
  obtain ⟨y,hy,hqy⟩:=exists_dist_lt_of_hausdorffDist_lt hq hD (steklov_body_hausdorff_finite K L)
  have H:=dist_triangle4 p x y q
  rw [hpq,dist_comm y q] at H
  linarith only [H,hpx,hqy,dist_le_diam_of_mem L.compact.isBounded hx hy]

theorem steklov_body_diam_tendsto (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    Tendsto (fun n=>diam (K n).carrier) atTop (𝓝 (diam L.carrier)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have H:=Metric.tendsto_nhds.1 hD (ε/3) (by positivity)
  filter_upwards [H] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] at hn
  have H1:=steklov_body_diam_one_side (K n) L hn
  have H2:=steklov_body_diam_one_side L (K n) (by rwa [hausdorffDist_comm])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [H1,H2,hε]

theorem steklov_body_eventual_bound (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    ∃ C:ℝ,0<C ∧ (∀ z∈L.carrier,‖z‖≤C) ∧ ∀ᶠ n in atTop,∀ z∈(K n).carrier,‖z‖≤C := by
  obtain ⟨M,hM⟩:=L.compact.isBounded.exists_norm_le
  refine ⟨|M|+1,by positivity,fun z hz=>(hM z hz).trans (by linarith [le_abs_self M]),?_⟩
  have H:=Metric.tendsto_nhds.1 hD 1 zero_lt_one
  filter_upwards [H] with n hn z hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] at hn
  obtain ⟨w,hw,hd⟩:=exists_dist_lt_of_hausdorffDist_lt hz hn (steklov_body_hausdorff_finite (K n) L)
  have H:=norm_sub_le_norm_sub_add_norm_sub z w (0:Plane)
  simp only [sub_zero] at H
  rw [dist_eq_norm] at hd
  linarith only [H,hd,hM w hw,le_abs_self M]
#print axioms steklov_body_diam_tendsto
#print axioms steklov_body_eventual_bound
end SharpSteklov
