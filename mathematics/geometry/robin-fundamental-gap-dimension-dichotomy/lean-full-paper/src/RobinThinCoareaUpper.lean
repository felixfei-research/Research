import RobinThinCoareaLower
import RobinThinWallNorms
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinSmoothing
set_option maxHeartbeats 900000
def thinSlopeConstant (D ε : ℝ) : ℝ := 1+(ε/(5*D))^2
theorem thin_slope_constant_ge (D ε : ℝ) : 1≤thinSlopeConstant D ε := by unfold thinSlopeConstant; linarith [sq_nonneg (ε/(5*D))]
theorem thin_wall_norm_lateral_le (k : ℕ) (D ε : ℝ) (j : (Fin (k+2)×Bool) ⊕ (Bool×Bool×Bool)) :
    ‖thinPhysicalWall k D ε (.inr j)‖≤thinSlopeConstant D ε*thinProjectedV k D ε (.inr j) := by
  rcases j with ⟨i,s⟩|⟨s,t,r⟩
  · rw [thin_wall_norm_coord,thin_projected_v_coord,mul_one]
    exact thin_slope_constant_ge D ε
  · rw [thin_wall_norm_diag,thin_projected_v_diag]
    apply le_of_sq_le_sq
    · rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
      unfold thinSlopeConstant
      nlinarith [sq_nonneg (ε/(5*D)),sq_nonneg ((ε/(5*D))^2)]
    · exact mul_nonneg ((zero_le_one : (0:ℝ)≤1).trans (thin_slope_constant_ge D ε)) (Real.sqrt_nonneg _)
theorem thin_axial_active_boundary (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    (θ : Sphere (k+3)) (s : Bool)
    (h : thinPhysicalWall k D ε (.inl s) θ.val/(D/2)=radialGauge (thinPhysicalRegion k D ε hD hε) 0 θ.val) :
    |(radialRadius (thinPhysicalRegion k D ε hD hε) 0 θ•θ.val) 0|=D/2 := by
  let K:=thinPhysicalRegion k D ε hD hε
  have hG:=radial_gauge_pos K (thin_physical_origin k hD hε) (sphere_nonzero θ)
  have hW : thinPhysicalWall k D ε (.inl s) θ.val=sign s*θ.val 0 := by
    rw [thin_wall_inner,thinWallVector]
    change ⟪sign s•EuclideanSpace.single 0 (1:ℝ),θ.val⟫_ℝ=_
    simp [real_inner_smul_left,EuclideanSpace.inner_single_left]
  rw [hW] at h
  have hh : sign s*θ.val 0=radialGauge K 0 θ.val*(D/2) := (div_eq_iff (by positivity : D/2≠0)).mp h
  have hhh : |θ.val 0|=radialGauge K 0 θ.val*(D/2) := by
    have H:=congrArg abs hh
    rwa [abs_mul,sign_abs_one,one_mul,abs_of_pos (mul_pos hG (by positivity))] at H
  change |radialRadius K 0 θ*θ.val 0|=_
  rw [abs_mul,abs_of_pos (radial_radius_pos K (thin_physical_origin k hD hε) θ),hhh]
  unfold radialRadius
  field_simp
theorem thin_radial_weight_upper_ae (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF0 : ∀ z,0≤F z) (hEnd : ∀ z,|z 0|=D/2→F z=0) :
    let K:=thinPhysicalRegion k D ε hD hε
    ∀ᵐ θ : Sphere (k+3) ∂sphereMeasure (k+3),
      radialSurfaceWeight K 0 θ*F (radialRadius K 0 θ•θ.val) ≤
      thinSlopeConstant D ε*(projectedRadialWeight K (tailEmbed (k+1)) θ*F (radialRadius K 0 θ•θ.val)) := by
  let K:=thinPhysicalRegion k D ε hD hε
  let hc:=thin_physical_origin k hD hε
  let L:=thinPhysicalWall k D ε
  let b:=thinWallOffset k D ε
  have hb:=thin_physical_wall_offset_pos k hD hε
  have hK:=thin_physical_wall_eq k hD hε
  change ∀ᵐ θ : Sphere (k+3) ∂sphereMeasure (k+3),_
  filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ
  have hg:=polytope_wall_gauge K hc L b hb hK θ.val
  obtain ⟨j,hj⟩:=wall_max_attained L b θ.val
  have ha : L j θ.val/b j=radialGauge K 0 θ.val:=hj.trans hg.symm
  rcases j with s|j
  · have hz:=hEnd _ (thin_axial_active_boundary k hD hε θ s ha)
    rw [hz,mul_zero,mul_zero,mul_zero]
  · have H:=active_wall_gauge_fderiv K hc L b hb hK θ.val hθ (.inr j) ha
    unfold radialSurfaceWeight projectedRadialWeight
    rw [H,smul_comp,norm_smul,norm_smul]
    have H' := thin_wall_norm_lateral_le k D ε j
    change ‖L (.inr j)‖≤thinSlopeConstant D ε*‖(L (.inr j)).comp (tailEmbed (k+1))‖ at H'
    have hh := mul_le_mul_of_nonneg_left H' (norm_nonneg ((b (.inr j))⁻¹))
    have hh' := mul_le_mul_of_nonneg_left hh (pow_nonneg (radial_radius_pos K hc θ).le (k+3))
    have H'' := mul_le_mul_of_nonneg_right hh' (hF0 (radialRadius K 0 θ•θ.val))
    convert H'' using 1 <;> ring
theorem thin_coarea_surface_upper (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) (hF0 : ∀ z,0≤F z) (hEnd : ∀ z,|z 0|=D/2→F z=0) :
    (∫ z,F z ∂surfaceMeasure (thinPhysicalCentered k D ε hD hε))≤
      thinSlopeConstant D ε*(∫ x,thinSliceSurfaceReadout k D ε hD hε F x) := by
  let K:=thinPhysicalRegion k D ε hD hε
  let hc:=thin_physical_origin k hD hε
  rw [←thin_projected_coarea k hD hε hF,radial_surface_real_integral _ F hF.measurable,←integral_const_mul]
  change (∫ θ : Sphere (k+3),radialSurfaceWeight K 0 θ*F (radialBoundary K 0 θ) ∂sphereMeasure (k+3))≤_
  simp only [radialBoundary,zero_add]
  exact integral_mono_ae (radial_weighted_integrable K hc hF)
    ((projected_radial_integrable K hc _ (tail_embed_opNorm_le _) hF).const_mul _) (thin_radial_weight_upper_ae k hD hε hF0 hEnd)
#print axioms thin_slope_constant_ge
#print axioms thin_wall_norm_lateral_le
#print axioms thin_axial_active_boundary
#print axioms thin_radial_weight_upper_ae
#print axioms thin_coarea_surface_upper
end RobinFull
