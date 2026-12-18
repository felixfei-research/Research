import GranularSurface

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace GranularLocal

theorem exists_mid_angle (u : UnitSphere) :
    ∃ n : UnitSphere, 0<⟪u.val,n.val⟫ ∧ ⟪u.val,n.val⟫<1 := by
  have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
  have hu0 : u.val≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  haveI : Fact (Module.finrank ℝ Vel=2+1) := ⟨by simp [Vel,EuclideanSpace]⟩
  have hdim := Submodule.finrank_orthogonal_span_singleton (n:=2) (𝕜:=ℝ) hu0
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0<Module.finrank ℝ (ℝ ∙ u.val)ᗮ by rw [hdim]; decide)
  have hw0 : (w : Vel)≠0 := by intro h; apply hw; exact Subtype.ext h
  have hwn := norm_pos_iff.mpr hw0
  let w₁ : Vel := ‖(w : Vel)‖⁻¹ • (w:Vel)
  have hW : ‖w₁‖=1 := by simp [w₁,norm_smul, abs_of_pos (inv_pos.mpr hwn),hwn.ne']
  have hOrth : ⟪u.val,w₁⟫=0 := by
    have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    simp [w₁,real_inner_smul_right,hh]
  have hsum : ‖u.val+w₁‖^2=2 := by rw [norm_add_sq_real, hu,hW,hOrth]; norm_num
  have hn : 1<‖u.val+w₁‖ := by
    by_contra! h
    have hn0 := norm_nonneg (u.val+w₁)
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr h) (show 0≤1+‖u.val+w₁‖ by linarith)]
  have hn0 : 0<‖u.val+w₁‖ := zero_lt_one.trans hn
  let n : UnitSphere := ⟨‖u.val+w₁‖⁻¹ • (u.val+w₁),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn0), inv_mul_cancel₀ hn0.ne'])⟩
  have hangle : ⟪u.val,n.val⟫=‖u.val+w₁‖⁻¹ := by
    change ⟪u.val, ‖u.val+w₁‖⁻¹ • (u.val+w₁)⟫=_
    rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hu,hOrth]
    ring
  exact ⟨n,by rw [hangle]; exact inv_pos.mpr hn0,by rw [hangle]; exact inv_lt_one_of_one_lt₀ hn⟩

theorem gainAngular_nonneg (e : ℝ) (u n : UnitSphere) : 0≤gainAngular e u n := by
  have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
  unfold gainAngular
  refine mul_nonneg (le_max_left _ _) (sub_nonneg.mpr ?_)
  simpa [sub_add_cancel,hu] using norm_add_le (u.val-kick e u.val 0 (impactOfSphere n))
    (kick e u.val 0 (impactOfSphere n))

theorem positive_gainAngular_integral {e : ℝ} (he : 0≤e) (he1 : e≤1) (u : UnitSphere) :
    0<∫ n, gainAngular e u n ∂physicalArea := by
  have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
  have hu0 : u.val≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  obtain ⟨n,hn₀,hn₁⟩ := exists_mid_angle u
  have hn : ‖n.val‖=1 := mem_sphere_zero_iff_norm.mp n.property
  have hv : Continuous (gainAngular e u) := by
    unfold gainAngular kick
    change Continuous (fun n : UnitSphere => max 0 ⟪u.val,n.val⟫ *
      (‖u.val - ((((1+e)/2)*⟪u.val-0,n.val⟫) • n.val)‖+
        ‖(((1+e)/2)*⟪u.val-0,n.val⟫) • n.val‖-1))
    fun_prop
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hi : Integrable (gainAngular e u) physicalArea := hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hq₀,hq₁⟩ := GranularCollision.restitution_bounds e he he1
  have hc := (GranularCollision.exact_contrast u.val n.val ((1+e)/2) hn hu0 hq₀ hq₁
    (by simpa [GranularCollision.impact,hu] using hn₀)
    (by simpa [GranularCollision.impact,hu] using hn₁)).2.2
  have hh : 1<‖u.val-kick e u.val 0 (impactOfSphere n)‖+‖kick e u.val 0 (impactOfSphere n)‖ := by
    simpa [GranularCollision.vSpeed,GranularCollision.wSpeed,GranularCollision.vpost,
      GranularCollision.wpost,kick,impactOfSphere,hu] using hc
  have hp : 0<gainAngular e u n :=
    mul_pos (lt_of_lt_of_le hn₀ (le_max_right _ _)) (sub_pos.mpr hh)
  exact integral_pos_of_integrable_nonneg_nonzero hv hi (fun n => gainAngular_nonneg e u n) hp.ne'

end GranularLocal
