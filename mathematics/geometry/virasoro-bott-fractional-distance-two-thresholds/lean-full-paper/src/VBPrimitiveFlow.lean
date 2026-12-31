import VBPositivePrimitive
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

variable {q : ℝ→ℝ} (hs : ContDiff ℝ ∞ q) (hp : ∀ x,0<q x) (hper : Periodic q turn)

def vbInv : ℝ→ℝ := (vbPrimitiveIso hs.continuous hp hper).symm

theorem vb_inv_left (x : ℝ) : vbInv hs hp hper (vbPrimitive q x)=x :=
  (vbPrimitiveIso hs.continuous hp hper).symm_apply_apply x

theorem vb_inv_right (x : ℝ) : vbPrimitive q (vbInv hs hp hper x)=x :=
  (vbPrimitiveIso hs.continuous hp hper).apply_symm_apply x

theorem vb_inv_deck (x : ℝ) :
    vbInv hs hp hper (x+vbPrimitive q turn)=vbInv hs hp hper x+turn := by
  apply (vb_primitive_strict hs.continuous hp).injective
  rw [vb_inv_right,vb_primitive_deck hs.continuous hper,vb_inv_right]

theorem vb_inv_smooth : ContDiff ℝ ∞ (vbInv hs hp hper) :=
  vb_primitive_inv_smooth hs hp hper

theorem vb_inv_deriv (x : ℝ) :
    HasDerivAt (vbInv hs hp hper) (q (vbInv hs hp hper x))⁻¹ x := by
  have hd := ((vb_inv_smooth hs hp hper).differentiable (by simp) x).hasDerivAt
  have H := (vb_primitive_deriv hs.continuous (vbInv hs hp hper x)).comp x hd
  have H' : HasDerivAt (fun x => vbPrimitive q (vbInv hs hp hper x)) 1 x := by
    simp_rw [vb_inv_right]
    exact hasDerivAt_id x
  have he := H.unique H'
  have hq := (hp (vbInv hs hp hper x)).ne'
  have hd' : deriv (vbInv hs hp hper) x=(q (vbInv hs hp hper x))⁻¹ := by
    field_simp [hq]
    simpa [mul_comm] using he
  rwa [hd'] at hd

def vbTravel (tx : ℝ×ℝ) : ℝ := tx.1 + vbInv hs hp hper (vbPrimitive q tx.2-tx.1)
def vbTravelInv (tx : ℝ×ℝ) : ℝ := vbInv hs hp hper (vbPrimitive q (tx.2-tx.1)+tx.1)

theorem vb_travel_smooth : ContDiff ℝ ∞ (vbTravel hs hp hper) :=
  contDiff_fst.add ((vb_inv_smooth hs hp hper).comp (((vb_primitive_smooth hs).comp contDiff_snd).sub contDiff_fst))

theorem vb_travel_inv_smooth : ContDiff ℝ ∞ (vbTravelInv hs hp hper) :=
  (vb_inv_smooth hs hp hper).comp (((vb_primitive_smooth hs).comp (contDiff_snd.sub contDiff_fst)).add contDiff_fst)

theorem vb_travel_left (t x : ℝ) :
    vbTravelInv hs hp hper (t,vbTravel hs hp hper (t,x))=x := by
  unfold vbTravelInv vbTravel
  simp only [Prod.fst,Prod.snd,add_sub_cancel_left,vb_inv_right,sub_add_cancel,vb_inv_left]

theorem vb_travel_right (t x : ℝ) :
    vbTravel hs hp hper (t,vbTravelInv hs hp hper (t,x))=x := by
  unfold vbTravelInv vbTravel
  simp only [Prod.fst,Prod.snd,vb_inv_right,add_sub_cancel_right,vb_inv_left]
  ring

theorem vb_travel_deck (t x : ℝ) :
    vbTravel hs hp hper (t,x+turn)=vbTravel hs hp hper (t,x)+turn := by
  unfold vbTravel
  simp only [Prod.fst,Prod.snd,vb_primitive_deck hs.continuous hper]
  rw [show vbPrimitive q x+vbPrimitive q turn-t=vbPrimitive q x-t+vbPrimitive q turn by ring,vb_inv_deck]
  ring

theorem vb_travel_space (t x : ℝ) :
    HasDerivAt (fun y=>vbTravel hs hp hper (t,y))
      ((q (vbInv hs hp hper (vbPrimitive q x-t)))⁻¹*q x) x := by
  exact ((vb_inv_deriv hs hp hper (vbPrimitive q x-t)).comp x ((vb_primitive_deriv hs.continuous x).sub_const t)).const_add t

theorem vb_travel_time (t x : ℝ) :
    HasDerivAt (fun r=>vbTravel hs hp hper (r,x))
      (1-(q (vbInv hs hp hper (vbPrimitive q x-t)))⁻¹) t := by
  have h := (hasDerivAt_id t).add ((vb_inv_deriv hs hp hper (vbPrimitive q x-t)).comp t ((hasDerivAt_const t (vbPrimitive q x)).sub (hasDerivAt_id t)))
  convert h using 1 <;> ring

theorem vb_travel_zero (x : ℝ) : vbTravel hs hp hper (0,x)=x := by simp [vbTravel,vb_inv_left]

theorem vb_travel_endpoint (x : ℝ) :
    vbTravel hs hp hper (vbPrimitive q turn,x)=x+(vbPrimitive q turn-turn) := by
  unfold vbTravel
  simp only [Prod.fst,Prod.snd]
  have H := vb_inv_deck hs hp hper (vbPrimitive q x-vbPrimitive q turn)
  rw [sub_add_cancel,vb_inv_left] at H
  linarith

#print axioms vb_inv_deriv
#print axioms vb_travel_smooth
#print axioms vb_travel_inv_smooth
#print axioms vb_travel_left
#print axioms vb_travel_right
#print axioms vb_travel_deck
#print axioms vb_travel_space
#print axioms vb_travel_time
#print axioms vb_travel_endpoint
end VirasoroFull
