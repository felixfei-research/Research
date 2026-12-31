import VBPushCritical
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift
variable {q : ℝ→ℝ} (hs : ContDiff ℝ ∞ q) (hp : ∀ x,0<q x) (hper : Periodic q VirasoroDistance.turn)
variable (g : SmoothLift)

def vbConjTravel (tx : ℝ×ℝ) := g.f (vbTravel hs hp hper (tx.1,g.inv tx.2))
def vbConjTravelInv (tx : ℝ×ℝ) := g.f (vbTravelInv hs hp hper (tx.1,g.inv tx.2))

theorem vb_conj_travel_smooth : ContDiff ℝ ∞ (vbConjTravel hs hp hper g) :=
  g.smooth.comp ((vb_travel_smooth hs hp hper).comp (contDiff_fst.prodMk (g.smoothInv.comp contDiff_snd)))

theorem vb_conj_travel_inv_smooth : ContDiff ℝ ∞ (vbConjTravelInv hs hp hper g) :=
  g.smooth.comp ((vb_travel_inv_smooth hs hp hper).comp (contDiff_fst.prodMk (g.smoothInv.comp contDiff_snd)))

theorem vb_conj_travel_left (t x : ℝ) : vbConjTravelInv hs hp hper g (t,vbConjTravel hs hp hper g (t,x))=x := by
  unfold vbConjTravelInv vbConjTravel
  rw [g.leftInv,vb_travel_left,g.rightInv]

theorem vb_conj_travel_right (t x : ℝ) : vbConjTravel hs hp hper g (t,vbConjTravelInv hs hp hper g (t,x))=x := by
  unfold vbConjTravelInv vbConjTravel
  rw [g.leftInv,vb_travel_right,g.rightInv]

theorem vb_conj_travel_deck (t x : ℝ) :
    vbConjTravel hs hp hper g (t,x+VirasoroDistance.turn)=vbConjTravel hs hp hper g (t,x)+VirasoroDistance.turn := by
  unfold vbConjTravel
  simp only [VirasoroCritical.SmoothLift.inv_turn,vb_travel_deck,g.equivariant]

theorem vb_conj_travel_partial_pos (p : ℝ×ℝ) :
    0<spacePartial (vbConjTravel hs hp hper g) p := by
  obtain ⟨t,x⟩ := p
  have hD := ((g.smooth.differentiable (by simp) (vbTravel hs hp hper (t,g.inv x))).hasDerivAt.comp x
    ((vb_travel_space hs hp hper t (g.inv x)).comp x ((g.smoothInv.differentiable (by simp) x).hasDerivAt)))
  have hI : 0<deriv g.inv x := (VirasoroCritical.SmoothLift.inverse g).jacPos x
  have hEq := (spacePartial_hasDerivAt (vb_conj_travel_smooth hs hp hper g) t x).unique hD
  rw [hEq]
  exact mul_pos (g.jacPos _) (mul_pos (mul_pos (inv_pos.mpr (hp _)) (hp _)) hI)

def vbConjTravelLeg (T : ℝ) (hT : 0<T) : BaseLeg :=
  vbGlobalLeg (vb_conj_travel_smooth hs hp hper g) (vb_conj_travel_inv_smooth hs hp hper g)
    (vb_conj_travel_left hs hp hper g) (vb_conj_travel_right hs hp hper g)
    (vb_conj_travel_partial_pos hs hp hper g) (vb_conj_travel_deck hs hp hper g) T hT

theorem vb_conj_travel_leg_smooth (T : ℝ) (hT : 0<T) :
    (vbConjTravelLeg hs hp hper g T hT).JointSmooth := vb_global_leg_smooth ..

theorem vb_conj_travel_time (t x : ℝ) :
    HasDerivAt (fun r=>vbConjTravel hs hp hper g (r,x))
      (deriv g.f (vbTravel hs hp hper (t,g.inv x))*
        (1-(q (vbInv hs hp hper (vbPrimitive q (g.inv x)-t)))⁻¹)) t :=
  (g.smooth.differentiable (by simp) _).hasDerivAt.comp t (vb_travel_time hs hp hper t (g.inv x))

theorem vb_conj_travel_euler (T : ℝ) (hT : 0<T) (t x : ℝ) :
    (vbConjTravelLeg hs hp hper g T hT).euler t x =
    vbPush g ((vbTravelLeg hs hp hper T hT).euler t) x := by
  rw [vbPush,vb_travel_euler]
  change (↑(firstPartial (vbConjTravel hs hp hper g) (t,vbConjTravelInv hs hp hper g (t,x))):ℂ)=_
  rw [←(firstPartial_hasDerivAt (vb_conj_travel_smooth hs hp hper g) t _).deriv,(vb_conj_travel_time hs hp hper g t _).deriv]
  simp only [vbConjTravelInv]
  rw [g.leftInv]
  have he := vb_travel_right hs hp hper t (g.inv x)
  rw [he]
  have H : vbInv hs hp hper (vbPrimitive q (vbTravelInv hs hp hper (t,g.inv x))-t)=g.inv x-t := by
    unfold vbTravelInv
    rw [vb_inv_right,add_sub_cancel_right,vb_inv_left]
  rw [H]
  push_cast
  rfl

#print axioms vb_conj_travel_leg_smooth
#print axioms vb_conj_travel_euler
end VirasoroFull
