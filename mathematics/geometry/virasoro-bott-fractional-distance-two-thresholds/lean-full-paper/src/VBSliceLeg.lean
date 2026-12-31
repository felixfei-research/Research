import VBSmoothLiftBuild
import CircleKinematics
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift

variable {A B : ℝ×ℝ→ℝ} (hA : ContDiff ℝ ∞ A) (hB : ∀ t : ℝ, ContDiff ℝ ∞ (fun x=>B (t,x)))
  (hl : ∀ t, LeftInverse (fun x=>B (t,x)) (fun x=>A (t,x)))
  (hr : ∀ t, RightInverse (fun x=>B (t,x)) (fun x=>A (t,x)))
  (hp : ∀ p,0<spacePartial A p) (hper : ∀ t x,A (t,x+VirasoroDistance.turn)=A (t,x)+VirasoroDistance.turn)

def vbFamilyLiftSlice (t : ℝ) : SmoothLift where
  f := fun x=>A (t,x)
  inv := fun x=>B (t,x)
  leftInv := hl t
  rightInv := hr t
  smooth := hA.comp (contDiff_const.prodMk contDiff_id)
  smoothInv := hB t
  jacPos x := (spacePartial_hasDerivAt hA t x).deriv.symm ▸ hp (t,x)
  equivariant := hper t

theorem vb_log_eqSlice (t x : ℝ) :
    (vbFamilyLiftSlice hA hB hl hr hp hper t).ell x=vbLog A (t,x) := by
  unfold SmoothLift.ell vbFamilyLiftSlice vbLog
  rw [(spacePartial_hasDerivAt hA t x).deriv]

include hA hB hl hr hp hper in
theorem vb_log_time_periodicSlice (t x : ℝ) :
    firstPartial (vbLog A) (t,x+VirasoroDistance.turn)=firstPartial (vbLog A) (t,x) := by
  have hd := firstPartial_hasDerivAt (vb_log_smooth hA hp) t (x+VirasoroDistance.turn)
  have hd' := firstPartial_hasDerivAt (vb_log_smooth hA hp) t x
  have he : (fun r => vbLog A (r,x+VirasoroDistance.turn))=(fun r => vbLog A (r,x)) := by
    funext r
    rw [← vb_log_eqSlice hA hB hl hr hp hper,← vb_log_eqSlice hA hB hl hr hp hper]
    exact (vbFamilyLiftSlice hA hB hl hr hp hper r).ell_periodic x
  rw [he] at hd
  exact hd.unique hd'

def vbGlobalLegSlice (T : ℝ) (hT : 0<T) : BaseLeg where
  duration := T
  duration_pos := hT
  lift := vbFamilyLiftSlice hA hB hl hr hp hper
  phiT := fun t x=>firstPartial A (t,x)
  ellT := fun t x=>firstPartial (vbLog A) (t,x)
  ellX := fun t x=>spacePartial (vbLog A) (t,x)
  phi_cont := hA.continuous.continuousOn
  ell_cont := by
    apply (vb_log_smooth hA hp).continuous.continuousOn.congr
    intro p pp
    exact vb_log_eqSlice hA hB hl hr hp hper p.1 p.2
  phiT_cont := (firstPartial_contDiff hA).continuous.continuousOn
  ellT_cont := (firstPartial_contDiff (vb_log_smooth hA hp)).continuous.continuousOn
  ellX_cont := (spacePartial_smooth (vb_log_smooth hA hp)).continuous.continuousOn
  ellT_periodic t ht x := vb_log_time_periodicSlice hA hB hl hr hp hper t x
  ellX_exact t ht x := by
    rw [show (vbFamilyLiftSlice hA hB hl hr hp hper t).ell=(fun x=>vbLog A (t,x)) from funext (vb_log_eqSlice hA hB hl hr hp hper t)]
    exact spacePartial_hasDerivAt (vb_log_smooth hA hp) t x
  phiT_exact t ht x := firstPartial_hasDerivAt hA t x
  ellT_exact t ht x := by
    simp_rw [vb_log_eqSlice hA hB hl hr hp hper]
    exact firstPartial_hasDerivAt (vb_log_smooth hA hp) t x

theorem vb_global_leg_smoothSlice (T : ℝ) (hT : 0<T) :
    (vbGlobalLegSlice hA hB hl hr hp hper T hT).JointSmooth := by
  refine ⟨SmoothExt.of_global hA,?_,SmoothExt.of_global (firstPartial_contDiff (vb_log_smooth hA hp)),SmoothExt.of_global (spacePartial_smooth (vb_log_smooth hA hp))⟩
  exact (SmoothExt.of_global (vb_log_smooth hA hp)).congr (fun p _=> (vb_log_eqSlice hA hB hl hr hp hper p.1 p.2).symm)

#print axioms vb_global_leg_smoothSlice
end VirasoroFull
