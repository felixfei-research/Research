import SteklovAffineCompact
noncomputable section
open Set Filter Metric
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_affine_sim_dist (r : ℝ) (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b x y : Plane) :
    dist (steklovAffineSim r U b x) (steklovAffineSim r U b y)=r*dist x y := by
  unfold steklovAffineSim
  rw [dist_add_right,dist_smul₀,U.isometry.dist_eq,Real.norm_eq_abs,abs_of_pos hr]

theorem steklov_affine_sim_diff (r s : ℝ) (U V : Plane≃ₗᵢ[ℝ]Plane) (b c z : Plane) :
    dist (steklovAffineSim r U b z) (steklovAffineSim s V c z)≤
      ‖r • U.toContinuousLinearEquiv.toContinuousLinearMap-s • V.toContinuousLinearEquiv.toContinuousLinearMap‖*‖z‖+
        ‖b-c‖ := by
  let A:=r • U.toContinuousLinearEquiv.toContinuousLinearMap-s • V.toContinuousLinearEquiv.toContinuousLinearMap
  rw [dist_eq_norm]
  have H : steklovAffineSim r U b z-steklovAffineSim s V c z=A z+(b-c) := by
    unfold steklovAffineSim A
    change r • U z+b-(s • V z+c)=r • U z-s • V z+(b-c)
    abel
  rw [H]
  exact (norm_add_le _ _).trans (add_le_add_right (A.le_opNorm z) _)

theorem steklov_affine_images_hausdorff_tendsto (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (r : ℕ→ℝ) (s : ℝ) (hs : 0<s) (U : ℕ→Plane≃ₗᵢ[ℝ]Plane) (V : Plane≃ₗᵢ[ℝ]Plane)
    (b : ℕ→Plane) (c : Plane)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 s))
    (hU : Tendsto (fun n=>(U n).toContinuousLinearEquiv.toContinuousLinearMap) atTop
      (𝓝 V.toContinuousLinearEquiv.toContinuousLinearMap))
    (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n=>hausdorffDist (steklovAffineSim (r n) (U n) (b n) '' (K n).carrier)
      (steklovAffineSim s V c '' L.carrier)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hCL,hCK⟩:=steklov_body_eventual_bound K L hD
  let E n:=‖r n • (U n).toContinuousLinearEquiv.toContinuousLinearMap-
    s • V.toContinuousLinearEquiv.toContinuousLinearMap‖*C+‖b n-c‖
  have hE : Tendsto E atTop (𝓝 0) := by
    have H := (hr.smul hU).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>s • V.toContinuousLinearEquiv.toContinuousLinearMap) atTop
      (𝓝 (s • V.toContinuousLinearEquiv.toContinuousLinearMap)))
    have H1 := (H.norm.mul_const C).add ((hb.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>c) atTop (𝓝 c))).norm)
    simpa [E] using H1
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ:=ε/(4*(1+s))
  have hδ : 0<δ:=div_pos hε (by positivity)
  have H1:=Metric.tendsto_nhds.1 hD δ hδ
  have H2:=Metric.tendsto_nhds.1 hE (ε/4) (by positivity)
  filter_upwards [H1,H2,hCK] with n hn hEn hCkn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] at hn
  have hEn' : E n<ε/4 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hEn)
  have hUni (z : Plane) (hz : ‖z‖≤C) : dist (steklovAffineSim (r n) (U n) (b n) z)
      (steklovAffineSim s V c z)≤E n := (steklov_affine_sim_diff _ _ _ _ _ _ _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hz (norm_nonneg _)) _)
  have hFin:=steklov_body_hausdorff_finite (K n) L
  have hSmall : s*δ<ε/4 := by
    unfold δ
    rw [←mul_div_assoc,div_lt_iff₀ (show 0<4*(1+s) by positivity)]
    nlinarith only [hε]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  apply lt_of_le_of_lt _ (show ε/2<ε by linarith)
  apply hausdorffDist_le_of_mem_dist (show 0≤ε/2 by positivity)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hzw⟩:=exists_dist_lt_of_hausdorffDist_lt hz hn hFin
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    have H:=dist_triangle (steklovAffineSim (r n) (U n) (b n) z) (steklovAffineSim s V c z) (steklovAffineSim s V c w)
    rw [steklov_affine_sim_dist s hs] at H
    nlinarith only [H,hUni z (hCkn z hz),hEn',mul_lt_mul_of_pos_left hzw hs,hSmall]
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hz,hzw⟩:=exists_dist_lt_of_hausdorffDist_lt' hw hn hFin
    refine ⟨_,⟨z,hz,rfl⟩,?_⟩
    rw [dist_comm]
    have H:=dist_triangle (steklovAffineSim (r n) (U n) (b n) z) (steklovAffineSim s V c z) (steklovAffineSim s V c w)
    rw [steklov_affine_sim_dist s hs] at H
    nlinarith only [H,hUni z (hCkn z hz),hEn',mul_lt_mul_of_pos_left hzw hs,hSmall]
#print axioms steklov_affine_images_hausdorff_tendsto
end SharpSteklov
