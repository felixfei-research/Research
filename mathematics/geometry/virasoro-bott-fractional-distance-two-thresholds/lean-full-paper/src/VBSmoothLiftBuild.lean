import VBConjugateZero
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

variable {F : ℝ→ℝ} (hs : ContDiff ℝ ∞ F) (hp : ∀ x,0<deriv F x) (hper : ∀ x,F (x+turn)=F x+turn)

include hs hper in
theorem vb_lift_deriv_periodic : Periodic (deriv F) turn := by
  intro x
  have H : HasDerivAt (fun y : ℝ=>y+turn) 1 x := (hasDerivAt_id x).add_const turn
  have A := (hs.differentiable (by simp) (x+turn)).hasDerivAt.comp x H
  have B := (hs.differentiable (by simp) x).hasDerivAt.add_const turn
  have h : (F ∘ fun y=>y+turn)=(fun y=>F y+turn) := funext hper
  rw [h] at A
  simpa using A.unique B

include hs hp hper in
theorem vb_lift_surj : Surjective F := by
  have hD := hs.continuous_deriv (by simp)
  have H (x : ℝ) : vbPrimitive (deriv F) x=F x-F 0 := by
    unfold vbPrimitive
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>(hs.differentiable (by simp) x).hasDerivAt) (hD.intervalIntegrable ..)
  intro y
  obtain ⟨x,hx⟩ := vb_primitive_surj hD hp (vb_lift_deriv_periodic hs hper) (y-F 0)
  rw [H] at hx
  exact ⟨x,by linarith⟩

def vbLiftOf : SmoothLift := by
  let e := StrictMono.orderIsoOfSurjective F (strictMono_of_deriv_pos hp) (vb_lift_surj hs hp hper)
  exact {
    f := F
    inv := e.symm
    leftInv := e.symm_apply_apply
    rightInv := e.apply_symm_apply
    smooth := hs
    smoothInv := e.toHomeomorph.contDiff_symm_deriv (fun x=>(hp x).ne') (fun x=>(hs.differentiable (by simp) x).hasDerivAt) hs
    jacPos := hp
    equivariant := hper
  }

def vbMixFun (g f : SmoothLift) (a x : ℝ) := (1-a)*g.f x+a*f.f x

theorem vb_mix_smooth (g f : SmoothLift) (a : ℝ) : ContDiff ℝ ∞ (vbMixFun g f a) :=
  (contDiff_const.mul g.smooth).add (contDiff_const.mul f.smooth)

theorem vb_mix_deriv (g f : SmoothLift) (a x : ℝ) :
    HasDerivAt (vbMixFun g f a) ((1-a)*deriv g.f x+a*deriv f.f x) x :=
  (((g.smooth.differentiable (by simp) x).hasDerivAt).const_mul (1-a)).add
    (((f.smooth.differentiable (by simp) x).hasDerivAt).const_mul a)

theorem vb_mix_pos (g f : SmoothLift) {a : ℝ} (ha : a∈Icc (0:ℝ) 1) (x : ℝ) :
    0<deriv (vbMixFun g f a) x := by
  rw [(vb_mix_deriv g f a x).deriv]
  rcases ha.1.eq_or_lt with rfl | h
  · simpa using g.jacPos x
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) (g.jacPos x).le) (mul_pos h (f.jacPos x))

theorem vb_mix_deck (g f : SmoothLift) (a x : ℝ) :
    vbMixFun g f a (x+turn)=vbMixFun g f a x+turn := by
  unfold vbMixFun
  rw [g.equivariant,f.equivariant]
  ring

def vbMixLift (g f : SmoothLift) (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : SmoothLift :=
  vbLiftOf (vb_mix_smooth g f a) (vb_mix_pos g f ha) (vb_mix_deck g f a)

theorem vb_mix_zero (g f : SmoothLift) : vbMixLift g f 0 (by simp)=g := by
  apply SmoothLift.ext_f
  funext x
  change vbMixFun g f 0 x=g.f x
  simp [vbMixFun]

theorem vb_mix_one (g f : SmoothLift) : vbMixLift g f 1 (by simp)=f := by
  apply SmoothLift.ext_f
  funext x
  change vbMixFun g f 1 x=f.f x
  simp [vbMixFun]

#print axioms vb_lift_surj
#print axioms vb_mix_zero
#print axioms vb_mix_one
end VirasoroFull
