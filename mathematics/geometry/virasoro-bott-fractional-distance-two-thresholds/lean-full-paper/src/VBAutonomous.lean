import VBSliceLeg
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance
variable {v : ℝ→ℝ} (hs : ContDiff ℝ ∞ v) (hp : ∀ x,0<v x) (hper : Periodic v turn)

def vbInvV : ℝ→ℝ := fun x=>(v x)⁻¹
include hs hp in
theorem vb_inv_v_smooth : ContDiff ℝ ∞ (vbInvV (v:=v)) := hs.inv (fun x=>(hp x).ne')
include hp in
theorem vb_inv_v_pos (x : ℝ) : 0<vbInvV (v:=v) x := inv_pos.mpr (hp x)
include hper in
theorem vb_inv_v_periodic : Periodic (vbInvV (v:=v)) turn := fun x=>congrArg Inv.inv (hper x)

def vbAutFlow (t x : ℝ) := vbInv (vb_inv_v_smooth hs hp) (vb_inv_v_pos hp) (vb_inv_v_periodic hper)
    (vbPrimitive (vbInvV (v:=v)) x+t)

theorem vb_aut_zero (x : ℝ) : vbAutFlow hs hp hper 0 x=x := by simp [vbAutFlow,vb_inv_left]

theorem vb_aut_time (t x : ℝ) :
    HasDerivAt (fun r=>vbAutFlow hs hp hper r x) (v (vbAutFlow hs hp hper t x)) t := by
  have H := (vb_inv_deriv (vb_inv_v_smooth hs hp) (vb_inv_v_pos hp) (vb_inv_v_periodic hper)
    (vbPrimitive (vbInvV (v:=v)) x+t)).comp t ((hasDerivAt_id t).const_add (vbPrimitive (vbInvV (v:=v)) x))
  simpa [vbAutFlow,vbInvV,Function.comp_def] using H

theorem vb_aut_space (t x : ℝ) :
    HasDerivAt (vbAutFlow hs hp hper t) (v (vbAutFlow hs hp hper t x)/v x) x := by
  have H := (vb_inv_deriv (vb_inv_v_smooth hs hp) (vb_inv_v_pos hp) (vb_inv_v_periodic hper)
    (vbPrimitive (vbInvV (v:=v)) x+t)).comp x ((vb_primitive_deriv (vb_inv_v_smooth hs hp).continuous x).add_const t)
  simpa [vbAutFlow,vbInvV,Function.comp_def,div_eq_mul_inv] using H

theorem vb_aut_smooth (t : ℝ) : ContDiff ℝ ∞ (vbAutFlow hs hp hper t) :=
  (vb_inv_smooth (vb_inv_v_smooth hs hp) (vb_inv_v_pos hp) (vb_inv_v_periodic hper)).comp
    ((vb_primitive_smooth (vb_inv_v_smooth hs hp)).add contDiff_const)

theorem vb_aut_deck (t x : ℝ) : vbAutFlow hs hp hper t (x+turn)=vbAutFlow hs hp hper t x+turn := by
  unfold vbAutFlow
  rw [vb_primitive_deck (vb_inv_v_smooth hs hp).continuous (vb_inv_v_periodic hper)]
  rw [show vbPrimitive (vbInvV (v:=v)) x+vbPrimitive (vbInvV (v:=v)) turn+t=
    vbPrimitive (vbInvV (v:=v)) x+t+vbPrimitive (vbInvV (v:=v)) turn by ring,vb_inv_deck]

def vbAutLift (t : ℝ) : SmoothLift :=
  vbLiftOf (vb_aut_smooth hs hp hper t) (fun x=>by rw [(vb_aut_space hs hp hper t x).deriv]; exact div_pos (hp _) (hp _)) (vb_aut_deck hs hp hper t)

include hs hp in
theorem vb_aut_primitive_period_pos : 0<vbPrimitive (vbInvV (v:=v)) turn := by
  have H := vb_primitive_strict (vb_inv_v_smooth hs hp).continuous (vb_inv_v_pos hp)
    (show (0:ℝ)<turn by unfold turn; positivity)
  simpa [vbPrimitive] using H

def vbAutConjugator : SmoothLift :=
  vbLiftOf (F:=fun x=> (turn/vbPrimitive (vbInvV (v:=v)) turn)*vbPrimitive (vbInvV (v:=v)) x)
    (contDiff_const.mul (vb_primitive_smooth (vb_inv_v_smooth hs hp)))
    (fun x=>by rw [((vb_primitive_deriv (vb_inv_v_smooth hs hp).continuous x).const_mul _).deriv]
               exact mul_pos (div_pos (by unfold turn; positivity) (vb_aut_primitive_period_pos hs hp)) (vb_inv_v_pos hp x))
    (fun x=>by dsimp only; rw [vb_primitive_deck (vb_inv_v_smooth hs hp).continuous (vb_inv_v_periodic hper)]; field_simp [(vb_aut_primitive_period_pos hs hp).ne'])

theorem vb_aut_conjugate (t : ℝ) :
    vbAutLift hs hp hper t=vbConjRotation (VirasoroCritical.SmoothLift.inverse (vbAutConjugator hs hp hper))
      (turn/vbPrimitive (vbInvV (v:=v)) turn*t) := by
  apply SmoothLift.ext_f
  funext x
  change vbAutFlow hs hp hper t x = (vbAutConjugator hs hp hper).inv
    ((vbAutConjugator hs hp hper).f x+turn/vbPrimitive (vbInvV (v:=v)) turn*t)
  apply (vbAutConjugator hs hp hper).leftInv.injective
  rw [(vbAutConjugator hs hp hper).rightInv]
  change (turn/vbPrimitive (vbInvV (v:=v)) turn)*vbPrimitive (vbInvV (v:=v)) (vbAutFlow hs hp hper t x)=
    (turn/vbPrimitive (vbInvV (v:=v)) turn)*vbPrimitive (vbInvV (v:=v)) x+turn/vbPrimitive (vbInvV (v:=v)) turn*t
  rw [show vbPrimitive (vbInvV (v:=v)) (vbAutFlow hs hp hper t x)=vbPrimitive (vbInvV (v:=v)) x+t from vb_inv_right ..]
  ring

theorem vb_aut_zero_distance {t : ℝ} (ht : 0≤t) :
    smoothBaseDistance (1/2) SmoothLift.idLift (vbAutLift hs hp hper t)=0 := by
  rw [vb_aut_conjugate]
  exact vb_conj_rotation_zero _ (mul_nonneg (div_nonneg (by unfold turn; positivity) (vb_aut_primitive_period_pos hs hp).le) ht)

#print axioms vb_aut_time
#print axioms vb_aut_space
#print axioms vb_aut_zero_distance
end VirasoroFull
