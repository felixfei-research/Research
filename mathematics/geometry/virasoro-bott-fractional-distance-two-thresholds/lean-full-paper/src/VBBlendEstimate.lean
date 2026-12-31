import VBBlendLeg
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCollapse

theorem vb_inverse_deriv (g : SmoothLift) (x : ℝ) :
    deriv g.inv x=(deriv g.f (g.inv x))⁻¹ := by
  have H := (g.smooth.differentiable (by simp) (g.inv x)).hasDerivAt.comp x
    ((g.smoothInv.differentiable (by simp) x).hasDerivAt)
  have he : g.f ∘ g.inv=id := funext g.rightInv
  rw [he] at H
  have h := H.unique (hasDerivAt_id x)
  field_simp [(g.jacPos (g.inv x)).ne']
  linarith

theorem vb_blend_euler_smooth (g f : SmoothLift) (t : ℝ) :
    ContDiff ℝ ∞ ((vbBlendLeg g f).euler t) := by
  rw [show ((vbBlendLeg g f).euler t)=(fun x=>((deriv vbBlend t*(f.f (((vbBlendLeg g f).lift t).inv x)-g.f (((vbBlendLeg g f).lift t).inv x)):ℝ):ℂ)) from funext (vb_blend_euler g f t)]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((f.smooth.sub g.smooth).comp ((vbBlendLeg g f).lift t).smoothInv))

theorem vb_blend_euler_periodic (g f : SmoothLift) (t : ℝ) :
    Periodic ((vbBlendLeg g f).euler t) period := by
  intro x
  rw [vb_blend_euler,vb_blend_euler,show period=turn by rfl,VirasoroCritical.SmoothLift.inv_turn,f.equivariant,g.equivariant]
  congr 2
  ring

theorem vb_blend_deriv_euler (g f : SmoothLift) (t x : ℝ) :
    deriv ((vbBlendLeg g f).euler t) x =
      ((deriv vbBlend t*(deriv f.f (((vbBlendLeg g f).lift t).inv x)-deriv g.f (((vbBlendLeg g f).lift t).inv x))/
        deriv ((vbBlendLeg g f).lift t).f (((vbBlendLeg g f).lift t).inv x):ℝ):ℂ) := by
  let p := (vbBlendLeg g f).lift t
  let y := p.inv x
  have H := ((((f.smooth.differentiable (by simp) y).hasDerivAt.sub (g.smooth.differentiable (by simp) y).hasDerivAt).const_mul (deriv vbBlend t)).comp x
    ((p.smoothInv.differentiable (by simp) x).hasDerivAt)).ofReal_comp
  have he : (vbBlendLeg g f).euler t=(fun x=>((deriv vbBlend t*(f.f (p.inv x)-g.f (p.inv x)):ℝ):ℂ)) := funext (vb_blend_euler g f t)
  rw [he]
  change deriv _ x=_
  rw [show deriv (fun x:ℝ=>((deriv vbBlend t*(f.f (p.inv x)-g.f (p.inv x)):ℝ):ℂ)) x= _ from H.deriv]
  rw [vb_inverse_deriv]
  rfl

theorem vb_blend_lower_jac (g f : SmoothLift) {m : ℝ} (hg : ∀ x,m≤deriv g.f x) (hf : ∀ x,m≤deriv f.f x) (t x : ℝ) :
    m≤deriv ((vbBlendLeg g f).lift t).f x := by
  rw [vb_blend_lift]
  change m≤deriv (vbMixFun g f (vbBlend t)) x
  rw [(vb_mix_deriv g f (vbBlend t) x).deriv]
  have h := vb_blend_range t
  have A := mul_le_mul_of_nonneg_left (hg x) (sub_nonneg.mpr h.2)
  have B := mul_le_mul_of_nonneg_left (hf x) h.1
  linarith

theorem vb_L2_bound {u : ℝ→ℂ} (hc : Continuous u) {A : ℝ} (hA : 0≤A) (h : ∀ x,‖u x‖≤A) :
    vbL2 u≤A^2 := by
  unfold vbL2
  apply (div_le_iff₀ period_pos).2
  have H := intervalIntegral.integral_mono_on period_pos.le ((hc.norm.pow 2).intervalIntegrable (μ:=volume) 0 period) intervalIntegrable_const
    (fun x _=>pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  simpa [mul_comm] using H

theorem vb_norm_mono {s t : ℝ} (hst : s≤t) (f : ℝ→ℂ) : normSq s f≤normSq t f := by
  unfold normSq
  apply ENNReal.tsum_le_tsum
  intro k
  unfold coeffWeight
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (k:ℝ)]) hst) (sq_nonneg _))

theorem vb_blend_distance_bound (g f : SmoothLift) {m E : ℝ}
    (hm : 0<m) (hE : 0≤E) (hg : ∀ x,m≤deriv g.f x) (hf : ∀ x,m≤deriv f.f x)
    (h0 : ∀ x,|f.f x-g.f x|≤E) (h1 : ∀ x,|deriv f.f x-deriv g.f x|≤E) :
    smoothBaseDistance (1/2) g f ≤ ENNReal.ofReal (2*Real.pi*(1+m⁻¹)*E) := by
  let p := vbBlendLeg g f
  let B := Real.pi*(1+m⁻¹)*E
  have hB : 0≤B := by dsimp [B]; positivity
  have hvel (t x : ℝ) : ‖p.euler t x‖≤B := by
    rw [show p.euler t x=(vbBlendLeg g f).euler t x from rfl,vb_blend_euler,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have H := mul_le_mul (vb_blend_deriv_bound t) (h0 ((p.lift t).inv x)) (abs_nonneg _) Real.pi_pos.le
    apply H.trans
    dsimp [B]
    nlinarith only [mul_nonneg (inv_nonneg.mpr hm.le) (mul_nonneg Real.pi_pos.le hE)]
  have hder (t x : ℝ) : ‖deriv (p.euler t) x‖≤B := by
    rw [show deriv (p.euler t) x=deriv ((vbBlendLeg g f).euler t) x from rfl,vb_blend_deriv_euler,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul]
    have hj := vb_blend_lower_jac g f hg hf t ((p.lift t).inv x)
    have hJ : 0<deriv (p.lift t).f ((p.lift t).inv x) := (p.lift t).jacPos _
    rw [abs_of_pos hJ,div_eq_mul_inv]
    have H := mul_le_mul (vb_blend_deriv_bound t) (h1 ((p.lift t).inv x)) (abs_nonneg _) Real.pi_pos.le
    have H' := mul_le_mul H ((inv_le_inv₀ hJ hm).2 hj) (inv_nonneg.mpr hJ.le) (mul_nonneg Real.pi_pos.le hE)
    apply H'.trans
    dsimp [B]
    nlinarith only [mul_nonneg Real.pi_pos.le hE]
  have hN (t : ℝ) : normSq (1/2) (p.euler t)≤ENNReal.ofReal (2*B^2) := by
    apply (vb_norm_mono (by norm_num : (1/2:ℝ)≤1) _).trans
    rw [vb_H1_parseval (vb_blend_euler_smooth g f t) (vb_blend_euler_periodic g f t)]
    apply ENNReal.ofReal_le_ofReal
    have H := add_le_add (vb_L2_bound (vb_blend_euler_smooth g f t).continuous hB (hvel t))
      (vb_L2_bound ((vb_blend_euler_smooth g f t).continuous_deriv (by simp)) hB (hder t))
    linarith
  have hbnd (t : ℝ) : p.baseSpeed (1/2) t≤ENNReal.ofReal (2*B) := by
    have hf : normSq (1/2) (p.euler t)≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN t)
    unfold BaseLeg.baseSpeed
    simp only [hf,if_false]
    apply ENNReal.ofReal_le_ofReal
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN t)
    rw [ENNReal.toReal_ofReal (by positivity : 0≤2*B^2)] at H
    nlinarith only [H,sq_nonneg B]
  have hlen : p.length (1/2)≤ENNReal.ofReal (2*B) := by
    unfold BaseLeg.length
    apply le_trans (lintegral_mono hbnd)
    change (∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal (2*B))≤_
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
  let P : BasePath (p.lift 0) (p.lift p.duration) := .step p (.nil _)
  have hP : P.JointSmooth := ⟨vb_blend_leg_smooth g f,trivial⟩
  have ha : p.lift 0=g := vb_blend_start g f
  have hb : p.lift p.duration=f := vb_blend_finish g f
  have Hcast := vb_path_cast P ha hb hP (1/2)
  apply (iInf_le _ ⟨(ha ▸ hb ▸ P : BasePath g f),Hcast.1⟩).trans
  rw [Hcast.2]
  change p.length (1/2)+0≤_
  rw [add_zero]
  exact hlen.trans (by dsimp [B]; ring_nf; exact le_rfl)

#print axioms vb_blend_distance_bound
end VirasoroFull
