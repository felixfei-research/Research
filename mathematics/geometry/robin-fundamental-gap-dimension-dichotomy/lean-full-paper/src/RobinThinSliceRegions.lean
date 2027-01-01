import RobinThinExpansionSlice
import RobinProjectedWallVariation
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin RobinSmoothing
set_option maxHeartbeats 900000
def thinSliceA (D ε x : ℝ) : ℝ := ε*shape D x
theorem thin_slice_params {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (t : ℝ) :
    0<ε+max t 0 ∧ 0≤thinSliceA D ε x+(2-Real.sqrt 2)*max t 0 ∧
    thinSliceA D ε x+(2-Real.sqrt 2)*max t 0≤ε+max t 0 := by
  have h := shape_bounds hD hx.le
  have hq : 0≤max t 0:=le_max_right _ _
  have hsq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have hsn := Real.sqrt_nonneg (2:ℝ)
  have h1 : 0≤2-Real.sqrt 2:=by nlinarith
  have h2 : 2-Real.sqrt 2≤1:=by nlinarith
  unfold thinSliceA
  refine ⟨by linarith,add_nonneg (mul_nonneg hε.le h.1) (mul_nonneg h1 hq),?_⟩
  have h3 := mul_le_mul_of_nonneg_left h.2 hε.le
  have h4 := mul_le_mul_of_nonneg_right h2 hq
  linarith
def thinSliceRegion (k : ℕ) (D ε x : ℝ) (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (t : ℝ) : Region (k+2) :=
  crossCutBoxRegion k (ε+max t 0) (thinSliceA D ε x+(2-Real.sqrt 2)*max t 0)
    (thin_slice_params hD hε hx t).1 (thin_slice_params hD hε hx t).2.2
theorem thin_slice_wall (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (t : ℝ) :
    (thinSliceRegion k D ε x hD hε hx t).carrier=
      expandedWallSet (crossWallL k) (crossWallB k ε (thinSliceA D ε x)) (fun j=>‖crossWallL k j‖) t := by
  rw [thinSliceRegion,cross_cut_box_region_carrier,cross_cut_box_wall_eq]
  ext z
  change (∀ j,crossWallL k j z<crossWallB k _ _ j) ↔ ∀ j,crossWallL k j z<crossWallB k _ _ j+max t 0*‖crossWallL k j‖
  apply forall_congr'
  intro j
  rcases j with ⟨i,s⟩|⟨s,r⟩
  · rw [crossWallB,crossWallB,cross_wall_norm_coord,mul_one]
  · rw [crossWallB,crossWallB,cross_wall_norm_diag]
    have he : 2*(ε+max t 0)-(thinSliceA D ε x+(2-Real.sqrt 2)*max t 0)=2*ε-thinSliceA D ε x+max t 0*Real.sqrt 2 := by ring
    rw [he]
theorem thin_slice_origin (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (t : ℝ) :
    (0:Point (k+2))∈(thinSliceRegion k D ε x hD hε hx t).carrier :=
  cross_cut_box_region_origin k _ _ (thin_slice_params hD hε hx t).1 (thin_slice_params hD hε hx t).2.2
theorem thin_slice_weighted_derivative (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2)
    {F : Point (k+2)→ℝ} (hF : Continuous F) :
    Tendsto (fun t : ℝ=>((∫ y in (thinSliceRegion k D ε x hD hε hx t).carrier,F y)-
      (∫ y in (thinSliceRegion k D ε x hD hε hx 0).carrier,F y))/t) (𝓝[>](0:ℝ))
      (𝓝 (∫ y,F y ∂surfaceMeasure (⟨thinSliceRegion k D ε x hD hε hx 0,0,thin_slice_origin k hD hε hx 0⟩ : CenteredRegion (k+2)))) := by
  let K:=thinSliceRegion k D ε x hD hε hx 0
  let hc:=thin_slice_origin k hD hε hx 0
  let L:=crossWallL k
  let b:=crossWallB k ε (thinSliceA D ε x)
  have hb (j : CrossFace k) : 0<b j := by
    have h := thin_slice_params hD hε hx 0
    simp only [max_self,mul_zero,add_zero] at h
    rcases j with j|j
    · exact hε
    · change 0<2*ε-thinSliceA D ε x
      linarith [h.2.2]
  have hK : K.carrier={z | ∀ j,L j z<b j} := by
    rw [thin_slice_wall k hD hε hx 0]
    simp [expandedWallSet,L,b]
  let S:=fun θ : Sphere (k+2)=>‖fderiv ℝ (radialGauge K 0) θ.val‖
  have hS : Measurable S := radial_gauge_deriv_measurable K 0
  have ha : ∀ᵐ θ : Sphere (k+2) ∂sphereMeasure (k+2),∀ j,L j θ.val/b j=radialGauge K 0 θ.val→‖L j‖/b j=S θ := by
    filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ j hj
    dsimp [S]
    rw [active_wall_gauge_fderiv K hc L b hb hK θ.val hθ j hj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hb j)),div_eq_mul_inv,mul_comm]
  have hDc : ∀ᶠ t : ℝ in 𝓝[>] 0,(thinSliceRegion k D ε x hD hε hx t).carrier={z | ∀ j,L j z<b j+t*‖L j‖} := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    rw [thin_slice_wall k hD hε hx t]
    simp [expandedWallSet,L,b,max_eq_left (le_of_lt (show 0<t from ht))]
  have H := weighted_wall_volume_derivative K hc (by omega) (thinSliceRegion k D ε x hD hε hx)
    (thin_slice_origin k hD hε hx) L b (fun j=>‖L j‖) hb hK (fun j=>norm_nonneg _) hDc S hS ha hF
  rw [radial_surface_real_integral _ F hF.measurable]
  simpa [radialSurfaceWeight,radialBoundary,S,K] using H
#print axioms thin_slice_params
#print axioms thin_slice_wall
#print axioms thin_slice_weighted_derivative
end RobinFull
