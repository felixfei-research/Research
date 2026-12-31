import SteklovAffineHausdorff
import SteklovActualBodySpectrum
import SteklovPerimeterTrim
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_affine_perimeter {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane)
    (b : Plane) (Ω : Set Plane) :
    steklovPerimeter (steklovAffineHomeo r hr.ne' U b '' Ω)=r*steklovPerimeter Ω := by
  unfold steklovPerimeter
  rw [←(steklovAffineHomeo r hr.ne' U b).image_frontier,steklov_affine_Hausdorff_image hr U b,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le]

theorem steklov_arbitrary_perimeter_pos (K : ActualPlanarConvexBody) : 0<steklovPerimeter K.carrier := by
  obtain ⟨B,F,p,q,hp,hq,hd,hFp,hFq,hB,hF⟩:=K.actual_diameter_normalization
  have hD:=K.actual_diameter_positive
  obtain ⟨U,b,hAff⟩:=steklov_similarity_affine (inv_pos.mpr hD) F
    (fun x y=>by rw [hF,div_eq_mul_inv,mul_comm])
  have H:=steklov_perimeter_pos B
  rw [hB,hAff,steklov_affine_perimeter (inv_pos.mpr hD) U b K.carrier] at H
  exact pos_of_mul_pos_right H (inv_nonneg.mpr hD.le)

theorem steklov_closed_limit_contains {S : ℕ→Set Plane} {T : Set Plane}
    (hS : ∀ n, IsCompact (S n)) (hT : IsCompact T) (hTN : T.Nonempty)
    (hC : Tendsto (fun n=>hausdorffDist (S n) T) atTop (𝓝 0))
    {z : Plane} (hz : ∀ n,z∈S n) : z∈T := by
  apply (hT.isClosed.mem_iff_infDist_zero hTN).mpr
  by_contra h
  have hp : 0 < infDist z T:=lt_of_le_of_ne infDist_nonneg (Ne.symm h)
  have H := Metric.tendsto_nhds.1 hC (infDist z T) hp
  obtain ⟨N,hN⟩:=eventually_atTop.1 H
  have hF := hausdorffEdist_ne_top_of_nonempty_of_bounded (show (S N).Nonempty from ⟨z,hz N⟩)
    hTN (hS N).isBounded hT.isBounded
  have H1 := infDist_le_hausdorffDist_of_mem (hz N) hF
  have H2 := hN N le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] at H2
  exact (not_lt_of_ge H1) H2

theorem steklov_normalization_limit_subseq (K : ℕ→ActualPlanarConvexBody) (L : ActualPlanarConvexBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∃ B : ℕ→DiameterAlignedBody,∃ V : DiameterAlignedBody,
      Tendsto (fun n=>hausdorffDist (B n).carrier V.carrier) atTop (𝓝 0) ∧
      steklovPerimeter V.carrier=steklovPerimeter L.carrier / diam L.carrier ∧
      (∀ n j,steklovActualEigenvalue (B n) j=diam (K (φ n)).carrier*steklovPhysicalEigenvalue (K (φ n)).carrier j) := by
  classical
  have H (n : ℕ):= (K n).actual_diameter_normalization
  choose B F p q hp hq hpq hFp hFq hB hF using H
  let r n := (diam (K n).carrier)⁻¹
  have hrPos (n : ℕ) : 0<r n := inv_pos.mpr (K n).actual_diameter_positive
  have hAff (n : ℕ) : ∃ U : Plane≃ₗᵢ[ℝ]Plane,∃ b:Plane,F n=steklovAffineHomeo (r n) (hrPos n).ne' U b := by
    apply steklov_similarity_affine (hrPos n)
    intro x y
    rw [hF n,div_eq_mul_inv,mul_comm]
  choose U b hU using hAff
  let d:=diam L.carrier
  have hd : 0<d:=L.actual_diameter_positive
  let s:=d⁻¹
  have hs : 0<s:=inv_pos.mpr hd
  have hrLim : Tendsto r atTop (𝓝 s) := (steklov_body_diam_tendsto K L hD).inv₀ hd.ne'
  obtain ⟨C,hC,hCL,hCK⟩:=steklov_body_eventual_bound K L hD
  have hBound : ∃ D:ℝ,0≤D ∧ ∀ᶠ n in atTop,‖b n‖≤D := by
    refine ⟨(s+1)*C,by positivity,?_⟩
    filter_upwards [hCK,(tendsto_order.1 hrLim).2 (s+1) (by linarith)] with n hn hrn
    have H : ‖b n‖=r n*‖p n‖ := by
      have H1 := steklov_affine_sim_dist (r n) (hrPos n) (U n) (b n) 0 (p n)
      have H2 : steklovAffineSim (r n) (U n) (b n) (p n)=0 := by
        have e:=hFp n
        rw [hU n,steklov_affine_homeo_apply] at e
        exact e.trans (planeCart_reconstruct (0:Plane))
      rw [H2,dist_zero_right,dist_zero_left] at H1
      simpa [steklovAffineSim] using H1
    rw [H]
    exact mul_le_mul hrn.le (hn _ (hp n)) (norm_nonneg _) (by positivity)
  obtain ⟨φ,hφ,V,c,hV,hc⟩:=steklov_affine_compact_subseq U b hBound
  let G:=steklovAffineHomeo s hs.ne' V c
  let Ω:=G '' L.carrier
  have hΩ : IsCompact Ω:=L.compact.image G.continuous
  have hΩnon : Ω.Nonempty:=L.solid.mono interior_subset |>.image _
  have hLim := steklov_affine_images_hausdorff_tendsto (fun n=>K (φ n)) L
    (fun n=>r (φ n)) s hs (fun n=>U (φ n)) V (fun n=>b (φ n)) c
    (hD.comp hφ.tendsto_atTop) (hrLim.comp hφ.tendsto_atTop) hV hc
  have hLimit : Tendsto (fun n=>hausdorffDist (B (φ n)).carrier Ω) atTop (𝓝 0) := by
    have H (n : ℕ) : (B (φ n)).carrier=steklovAffineSim (r (φ n)) (U (φ n)) (b (φ n)) '' (K (φ n)).carrier := by
      rw [hB,hU]
      rfl
    simpa only [H,Ω,G,steklov_affine_homeo_apply] using hLim
  have hConv : Convex ℝ Ω := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    refine ⟨a • x+b • y,L.convex hx hy ha hb hab,?_⟩
    change s • V (a • x+b • y)+c=a • (s • V x+c)+b • (s • V y+c)
    simp only [map_add,map_smul,smul_add,smul_comm s a,smul_comm s b]
    have E : a • c+b • c=c := by rw [←add_smul,hab,one_smul]
    nth_rw 1 [←E]
    abel
  have hSolid : (interior Ω).Nonempty := by
    unfold Ω
    rw [←G.image_interior]
    exact L.solid.image G
  have hDiam : diam Ω≤1 := by
    apply diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change dist (steklovAffineSim s V c x) (steklovAffineSim s V c y)≤1
    rw [steklov_affine_sim_dist s hs]
    exact (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem L.compact.isBounded hx hy) hs.le).trans_eq (inv_mul_cancel₀ hd.ne')
  let VBody : DiameterAlignedBody :=
    ⟨Ω,hΩ,hConv,hSolid,steklov_closed_limit_contains (S:=fun n=>(B (φ n)).carrier) (T:=Ω)
      (fun n=>(B (φ n)).compact) hΩ hΩnon hLimit (fun n=>(B (φ n)).left_point),
      steklov_closed_limit_contains (S:=fun n=>(B (φ n)).carrier) (T:=Ω)
      (fun n=>(B (φ n)).compact) hΩ hΩnon hLimit (fun n=>(B (φ n)).right_point),hDiam⟩
  refine ⟨φ,hφ,fun n=>B (φ n),VBody,hLimit,?_,?_⟩
  · change steklovPerimeter Ω=_
    unfold Ω G
    rw [steklov_affine_perimeter hs V c L.carrier]
    change d⁻¹*steklovPerimeter L.carrier=steklovPerimeter L.carrier/d
    ring
  · intro n j
    exact steklov_physical_similarity_covariance (K (φ n)) (B (φ n)) (F (φ n)) (hB _) (hF _) j
#print axioms steklov_normalization_limit_subseq
end SharpSteklov
