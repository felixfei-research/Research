import VBPrimitiveFlow
import CircleKinematics
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift

variable {A B : ℝ×ℝ→ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
  (hl : ∀ t, LeftInverse (fun x=>B (t,x)) (fun x=>A (t,x)))
  (hr : ∀ t, RightInverse (fun x=>B (t,x)) (fun x=>A (t,x)))
  (hp : ∀ p,0<spacePartial A p) (hper : ∀ t x,A (t,x+VirasoroDistance.turn)=A (t,x)+VirasoroDistance.turn)

def vbFamilyLift (t : ℝ) : SmoothLift where
  f := fun x=>A (t,x)
  inv := fun x=>B (t,x)
  leftInv := hl t
  rightInv := hr t
  smooth := hA.comp (contDiff_const.prodMk contDiff_id)
  smoothInv := hB.comp (contDiff_const.prodMk contDiff_id)
  jacPos x := (spacePartial_hasDerivAt hA t x).deriv.symm ▸ hp (t,x)
  equivariant := hper t

def vbLog (A : ℝ×ℝ→ℝ) (p : ℝ×ℝ) := Real.log (spacePartial A p)

include hA hp in
theorem vb_log_smooth : ContDiff ℝ ∞ (vbLog A) :=
  (spacePartial_smooth hA).log (fun x => (hp x).ne')

theorem vb_log_eq (t x : ℝ) :
    (vbFamilyLift hA hB hl hr hp hper t).ell x=vbLog A (t,x) := by
  unfold SmoothLift.ell vbFamilyLift vbLog
  rw [(spacePartial_hasDerivAt hA t x).deriv]

include hA hB hl hr hp hper in
theorem vb_log_time_periodic (t x : ℝ) :
    firstPartial (vbLog A) (t,x+VirasoroDistance.turn)=firstPartial (vbLog A) (t,x) := by
  have hd := firstPartial_hasDerivAt (vb_log_smooth hA hp) t (x+VirasoroDistance.turn)
  have hd' := firstPartial_hasDerivAt (vb_log_smooth hA hp) t x
  have he : (fun r => vbLog A (r,x+VirasoroDistance.turn))=(fun r => vbLog A (r,x)) := by
    funext r
    rw [← vb_log_eq hA hB hl hr hp hper,← vb_log_eq hA hB hl hr hp hper]
    exact (vbFamilyLift hA hB hl hr hp hper r).ell_periodic x
  rw [he] at hd
  exact hd.unique hd'

def vbGlobalLeg (T : ℝ) (hT : 0<T) : BaseLeg where
  duration := T
  duration_pos := hT
  lift := vbFamilyLift hA hB hl hr hp hper
  phiT := fun t x=>firstPartial A (t,x)
  ellT := fun t x=>firstPartial (vbLog A) (t,x)
  ellX := fun t x=>spacePartial (vbLog A) (t,x)
  phi_cont := hA.continuous.continuousOn
  ell_cont := by
    apply (vb_log_smooth hA hp).continuous.continuousOn.congr
    intro p pp
    exact vb_log_eq hA hB hl hr hp hper p.1 p.2
  phiT_cont := (firstPartial_contDiff hA).continuous.continuousOn
  ellT_cont := (firstPartial_contDiff (vb_log_smooth hA hp)).continuous.continuousOn
  ellX_cont := (spacePartial_smooth (vb_log_smooth hA hp)).continuous.continuousOn
  ellT_periodic t ht x := vb_log_time_periodic hA hB hl hr hp hper t x
  ellX_exact t ht x := by
    rw [show (vbFamilyLift hA hB hl hr hp hper t).ell=(fun x=>vbLog A (t,x)) from funext (vb_log_eq hA hB hl hr hp hper t)]
    exact spacePartial_hasDerivAt (vb_log_smooth hA hp) t x
  phiT_exact t ht x := firstPartial_hasDerivAt hA t x
  ellT_exact t ht x := by
    simp_rw [vb_log_eq hA hB hl hr hp hper]
    exact firstPartial_hasDerivAt (vb_log_smooth hA hp) t x

theorem vb_global_leg_smooth (T : ℝ) (hT : 0<T) :
    (vbGlobalLeg hA hB hl hr hp hper T hT).JointSmooth := by
  refine ⟨SmoothExt.of_global hA,?_,SmoothExt.of_global (firstPartial_contDiff (vb_log_smooth hA hp)),SmoothExt.of_global (spacePartial_smooth (vb_log_smooth hA hp))⟩
  exact (SmoothExt.of_global (vb_log_smooth hA hp)).congr (fun p _=> (vb_log_eq hA hB hl hr hp hper p.1 p.2).symm)

#print axioms vb_global_leg_smooth
end VirasoroFull
