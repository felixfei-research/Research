import VBBaseMetric
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift

def vbBlend (t : ℝ) := (1-Real.cos (Real.pi*t))/2
theorem vb_blend_range (t : ℝ) : vbBlend t∈Icc (0:ℝ) 1 := by
  unfold vbBlend
  exact ⟨by linarith [Real.cos_le_one (Real.pi*t)],by linarith [Real.neg_one_le_cos (Real.pi*t)]⟩
theorem vb_blend_smooth : ContDiff ℝ ∞ vbBlend := by unfold vbBlend; fun_prop
theorem vb_blend_deriv (t : ℝ) :
    HasDerivAt vbBlend (Real.pi*Real.sin (Real.pi*t)/2) t := by
  unfold vbBlend
  convert ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul Real.pi).cos)).div_const 2 using 1 <;> simp <;> ring
theorem vb_blend_deriv_bound (t : ℝ) : |deriv vbBlend t|≤Real.pi := by
  rw [(vb_blend_deriv t).deriv,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin (Real.pi*t),Real.sin_le_one (Real.pi*t)⟩) Real.pi_pos.le
  linarith [Real.pi_pos]

def vbBlendA (g f : SmoothLift) (p : ℝ×ℝ) := vbMixFun g f (vbBlend p.1) p.2
def vbBlendB (g f : SmoothLift) (p : ℝ×ℝ) := (vbMixLift g f (vbBlend p.1) (vb_blend_range p.1)).inv p.2

theorem vb_blend_A_smooth (g f : SmoothLift) : ContDiff ℝ ∞ (vbBlendA g f) :=
  ((contDiff_const.sub (vb_blend_smooth.comp contDiff_fst)).mul (g.smooth.comp contDiff_snd)).add
    ((vb_blend_smooth.comp contDiff_fst).mul (f.smooth.comp contDiff_snd))

theorem vb_blend_A_pos (g f : SmoothLift) (p : ℝ×ℝ) : 0<spacePartial (vbBlendA g f) p := by
  obtain ⟨t,x⟩ := p
  rw [←(spacePartial_hasDerivAt (vb_blend_A_smooth g f) t x).deriv]
  exact vb_mix_pos g f (vb_blend_range t) x

def vbBlendLeg (g f : SmoothLift) : BaseLeg :=
  vbGlobalLegSlice (B:=vbBlendB g f) (vb_blend_A_smooth g f)
    (fun t=>(vbMixLift g f (vbBlend t) (vb_blend_range t)).smoothInv)
    (fun t=>(vbMixLift g f (vbBlend t) (vb_blend_range t)).leftInv)
    (fun t=>(vbMixLift g f (vbBlend t) (vb_blend_range t)).rightInv)
    (vb_blend_A_pos g f) (fun t=>vb_mix_deck g f (vbBlend t)) 1 (by norm_num)

theorem vb_blend_leg_smooth (g f : SmoothLift) : (vbBlendLeg g f).JointSmooth := vb_global_leg_smoothSlice ..

theorem vb_blend_lift (g f : SmoothLift) (t : ℝ) :
    (vbBlendLeg g f).lift t=vbMixLift g f (vbBlend t) (vb_blend_range t) :=
  SmoothLift.ext_f rfl

theorem vb_blend_start (g f : SmoothLift) : (vbBlendLeg g f).lift 0=g := by
  rw [vb_blend_lift]
  apply SmoothLift.ext_f
  funext x
  change vbMixFun g f (vbBlend 0) x=g.f x
  simp [vbBlend,vbMixFun]

theorem vb_blend_finish (g f : SmoothLift) : (vbBlendLeg g f).lift 1=f := by
  rw [vb_blend_lift]
  apply SmoothLift.ext_f
  funext x
  change vbMixFun g f (vbBlend 1) x=f.f x
  simp [vbBlend,vbMixFun]

theorem vb_blend_time (g f : SmoothLift) (t x : ℝ) :
    HasDerivAt (fun r=>vbBlendA g f (r,x)) (deriv vbBlend t*(f.f x-g.f x)) t := by
  have hD := (vb_blend_smooth.differentiable (by simp) t).hasDerivAt
  have H := (((hasDerivAt_const t (1:ℝ)).sub hD).mul_const (g.f x)).add (hD.mul_const (f.f x))
  convert H using 1 <;> ring

theorem vb_blend_euler (g f : SmoothLift) (t x : ℝ) :
    (vbBlendLeg g f).euler t x=
      ((deriv vbBlend t*(f.f (((vbBlendLeg g f).lift t).inv x)-g.f (((vbBlendLeg g f).lift t).inv x)):ℝ):ℂ) := by
  let y := ((vbBlendLeg g f).lift t).inv x
  change (↑(firstPartial (vbBlendA g f) (t,y)):ℂ)=_
  rw [←(firstPartial_hasDerivAt (vb_blend_A_smooth g f) t y).deriv,(vb_blend_time g f t y).deriv]

#print axioms vb_blend_leg_smooth
#print axioms vb_blend_start
#print axioms vb_blend_finish
#print axioms vb_blend_euler
end VirasoroFull
