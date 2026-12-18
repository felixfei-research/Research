import GranularHotCold

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace GranularLocal

noncomputable def physicalAngularPair (e : ℝ) (φ : Vel→ℝ) (v w : Vel) : ℝ :=
  ∫ n : UnitSphere, collisionKernel e φ v w (impactOfSphere n) ∂physicalArea

theorem hot_cold_physical_lower {e Γ δ lam C D W R : ℝ} (he : 0≤e) (he1 : e≤1)
    (hδ : 0≤δ) (hΓ : δ≤Γ) (hlam : 0≤lam) (hC : 0≤C) (hD : 0≤D) (hW : 0≤W)
    (hR : 0<R) (hLarge : W+1≤R)
    (v w : Vel) (hv0 : R≤‖v‖) (hv1 : ‖v‖≤R+1) (hw : ‖w‖≤W)
    (φ : Vel→ℝ) (hφ : Continuous φ)
    (hfloor : ∀ x,‖x‖≤2*R → (Γ-δ)*‖x‖-C-2*lam*R≤φ x)
    (hhot : φ v≤(Γ+δ)*R) (hcold : φ w≤D) :
    ∃ u : UnitSphere,
    ‖v-w‖ * ((Γ-δ)*‖v-w‖*(∫ n, gainAngular e u n ∂physicalArea) -
      ((2*δ+4*lam)*R+3*Γ*W+2*C+D)*physicalArea.real univ) ≤ physicalAngularPair e φ v w := by
  let r := ‖v-w‖
  have hrv : ‖v‖≤r+‖w‖ := by simpa [r] using norm_add_le (v-w) w
  have hrW : R-W≤r := by linarith
  have hr : 0<r := by linarith
  let u : UnitSphere := ⟨r⁻¹ • (v-w),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne')⟩
  have hdir : v-w=r • u.val := by
    change v-w=r • r⁻¹ • (v-w)
    rw [smul_inv_smul₀ hr.ne']
  let E := (2*δ+4*lam)*R+3*Γ*W+2*C+D
  have hE : 0≤E := by have : 0≤Γ := hδ.trans hΓ; dsimp [E]; positivity
  refine ⟨u,?_⟩
  have hl n : r*((Γ-δ)*r*gainAngular e u n - E) ≤ collisionKernel e φ v w (impactOfSphere n) := by
    let n' := impactOfSphere n
    let k := kick e v w n'
    have hEnergy := unit_direction_energy he he1 v w n'
    have hnV : ‖v-k‖≤2*R := by
      have htotal := add_le_add (pow_le_pow_left₀ (norm_nonneg v) hv1 2)
        (pow_le_pow_left₀ (norm_nonneg w) hw 2)
      have hh : (R+1)^2+W^2 ≤ (2*R)^2 := by
        nlinarith only [mul_nonneg (show 0≤R-1-W by linarith) (show 0≤R-1+W by linarith),
          mul_nonneg (show 0≤R-1 by linarith) (show 0≤R+1 by positivity)]
      change ‖v-k‖^2+‖w+k‖^2 ≤ _ at hEnergy
      nlinarith only [hEnergy,htotal,hh,sq_nonneg ‖w+k‖,norm_nonneg (v-k),hR]
    have hnW : ‖w+k‖≤2*R := by
      have htotal := add_le_add (pow_le_pow_left₀ (norm_nonneg v) hv1 2)
        (pow_le_pow_left₀ (norm_nonneg w) hw 2)
      have hh : (R+1)^2+W^2 ≤ (2*R)^2 := by
        nlinarith only [mul_nonneg (show 0≤R-1-W by linarith) (show 0≤R-1+W by linarith),
          mul_nonneg (show 0≤R-1 by linarith) (show 0≤R+1 by positivity)]
      change ‖v-k‖^2+‖w+k‖^2 ≤ _ at hEnergy
      nlinarith only [hEnergy,htotal,hh,sq_nonneg ‖v-k‖,norm_nonneg (w+k),hR]
    let X := ‖u.val-kick e u.val 0 n'‖+‖kick e u.val 0 n'‖
    have hX := (realization_scaled_transfer e v w u n hr.le hdir).2.2
    change r*X-2*‖w‖≤‖v-k‖+‖w+k‖ at hX
    have hshift := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hΓ)
    have hWR := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hΓ)
    have hrv' := mul_le_mul_of_nonneg_left hrW (sub_nonneg.mpr hΓ)
    have hWδ := mul_nonneg hW hδ
    have hΔ : (Γ-δ)*r*(X-1)-E ≤ φ (v-k)+φ (w+k)-φ v-φ w := by
      dsimp [E]
      ring_nf at hshift hWR hrv' hWδ ⊢
      linarith only [hshift,hWR,hrv',hWδ,hfloor _ hnV,hfloor _ hnW,hhot,hcold]
    let q := max 0 ⟪u.val,n.val⟫
    have hq : 0≤q := le_max_left _ _
    have hq1 : q≤1 := incidence_upper u n
    have hqE : q*E≤E := by simpa using mul_le_mul_of_nonneg_right hq1 hE
    have hs : max 0 ⟪v-w,n'.val⟫=r*q := by
      change max 0 ⟪v-w,n.val⟫=r*max 0 ⟪u.val,n.val⟫
      rw [hdir,real_inner_smul_left,mul_max_of_nonneg _ _ hr.le,mul_zero]
    unfold collisionKernel gainAngular
    change r*((Γ-δ)*r*(q*(X-1))-E) ≤
      max 0 ⟪v-w,n'.val⟫*(φ (v-k)+φ (w+k)-φ v-φ w)
    rw [hs, mul_assoc r q]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have H := mul_le_mul_of_nonneg_left hΔ hq
    ring_nf at H hqE ⊢
    linarith only [H,hqE]
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hK : Continuous (fun n : UnitSphere => collisionKernel e φ v w (impactOfSphere n)) := by
    unfold collisionKernel kick
    change Continuous (fun n : UnitSphere => max 0 ⟪v-w,n.val⟫ *
      (φ (v-((((1+e)/2)*⟪v-w,n.val⟫) • n.val))+
        φ (w+((((1+e)/2)*⟪v-w,n.val⟫) • n.val))-φ v-φ w))
    fun_prop
  have hg : Integrable (gainAngular e u) physicalArea :=
    ((gainAngular_continuous e).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi := ((hg.const_mul ((Γ-δ)*r)).sub (integrable_const E)).const_mul r
  have h := integral_mono hi (hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hl
  rw [integral_const_mul] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul ((Γ-δ)*r)) (integrable_const E),integral_const_mul,integral_const] at h
  simpa [E,r,physicalAngularPair,smul_eq_mul,mul_comm (physicalArea.real univ)] using h

end GranularLocal
