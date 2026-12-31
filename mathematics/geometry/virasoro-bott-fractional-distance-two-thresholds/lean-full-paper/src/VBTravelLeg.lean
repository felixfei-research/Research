import VBPulseTune
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift
variable {q : ℝ→ℝ} (hs : ContDiff ℝ ∞ q) (hp : ∀ x,0<q x) (hper : Periodic q VirasoroDistance.turn)

theorem vb_travel_partial_pos (p : ℝ×ℝ) :
    0<spacePartial (vbTravel hs hp hper) p := by
  obtain ⟨t,x⟩ := p
  rw [← (spacePartial_hasDerivAt (vb_travel_smooth hs hp hper) t x).deriv,(vb_travel_space hs hp hper t x).deriv]
  exact mul_pos (inv_pos.mpr (hp _)) (hp _)

def vbTravelLeg (T : ℝ) (hT : 0<T) : BaseLeg :=
  vbGlobalLeg (vb_travel_smooth hs hp hper) (vb_travel_inv_smooth hs hp hper)
    (vb_travel_left hs hp hper) (vb_travel_right hs hp hper)
    (vb_travel_partial_pos hs hp hper) (vb_travel_deck hs hp hper) T hT

theorem vb_travel_leg_smooth (T : ℝ) (hT : 0<T) : (vbTravelLeg hs hp hper T hT).JointSmooth :=
  vb_global_leg_smooth .. 

theorem vb_travel_euler (T : ℝ) (hT : 0<T) (t x : ℝ) :
    (vbTravelLeg hs hp hper T hT).euler t x = ((1-(q (x-t))⁻¹:ℝ):ℂ) := by
  change (↑(firstPartial (vbTravel hs hp hper) (t,vbTravelInv hs hp hper (t,x))):ℂ)=_
  rw [← (firstPartial_hasDerivAt (vb_travel_smooth hs hp hper) t (vbTravelInv hs hp hper (t,x))).deriv,
      (vb_travel_time hs hp hper t (vbTravelInv hs hp hper (t,x))).deriv]
  have h : vbInv hs hp hper (vbPrimitive q (vbTravelInv hs hp hper (t,x))-t)=x-t := by
    unfold vbTravelInv
    rw [vb_inv_right,add_sub_cancel_right,vb_inv_left]
  rw [h]

theorem vb_travel_lift_zero (T : ℝ) (hT : 0<T) (x : ℝ) :
    ((vbTravelLeg hs hp hper T hT).lift 0).f x=x :=
  vb_travel_zero hs hp hper x

theorem vb_travel_lift_endpoint (hT : 0<vbPrimitive q VirasoroDistance.turn) (x : ℝ) :
    ((vbTravelLeg hs hp hper (vbPrimitive q VirasoroDistance.turn) hT).lift (vbPrimitive q VirasoroDistance.turn)).f x=
      x+(vbPrimitive q VirasoroDistance.turn-VirasoroDistance.turn) :=
  vb_travel_endpoint hs hp hper x

#print axioms vb_travel_leg_smooth
#print axioms vb_travel_euler
#print axioms vb_travel_lift_endpoint
end VirasoroFull
