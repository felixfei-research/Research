import OscillationCrossing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

open Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def R (u y : ℝ) := 1+(u/3)*y*(y-2*u)

theorem riccati_second {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hR : ∀ u, deriv F u = R u (F u)) (u : ℝ) :
    deriv (deriv F) u = F u*(F u-4*u)/3 + (2*u/3)*(F u-u)*deriv F u := by
  have hF := (hs.differentiable (by simp) u).hasDerivAt
  have hx := hasDerivAt_id u
  have H := ((((hx.div_const 3).mul hF).mul (hF.sub (hx.const_mul 2))).const_add 1)
  have E : (fun u => R u (F u)) = deriv F := (funext hR).symm
  change HasDerivAt (fun u => R u (F u)) _ u at H
  rw [E] at H
  rw [H.deriv]
  simp only [id_eq,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

theorem riccati_third {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hR : ∀ u, deriv F u = R u (F u)) (u : ℝ) :
    deriv (deriv (deriv F)) u =
      (2/3)*(2*(F u-2*u)*deriv F u+u*(deriv F u)^2-2*F u) +
        (2*u/3)*(F u-u)*deriv (deriv F) u := by
  have hF := (hs.differentiable (by simp) u).hasDerivAt
  have hD := ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) u).hasDerivAt
  have hx := hasDerivAt_id u
  have H := (((hF.mul (hF.sub (hx.const_mul 4))).div_const 3).add
    ((((hx.const_mul 2).div_const 3).mul (hF.sub hx)).mul hD))
  have E := funext (riccati_second hs hR)
  have HH := H.deriv
  simp only [id_eq,Pi.mul_apply,Pi.sub_apply,Pi.add_apply] at HH
  change deriv (fun x => F x * (F x-4*x)/3 + (2*x/3)*(F x-x)*deriv F x) u = _ at HH
  conv_lhs => rw [E, HH]
  ring

theorem riccati_curvature_root {u y d e : ℝ} (hu : u ≠ 0) (hy : 0<y)
    (h2 : 0 = y*(y-4*u)/3+(2*u/3)*(y-u)*d)
    (h3 : e = (2/3)*(2*(y-2*u)*d+u*d^2-2*y)) :
    e = -(y*(y/u-2)*((y/u)^2-2*(y/u)+4))/(2*(y/u-1)^2) := by
  let t := y/u
  have hy' : y = t*u := by
    unfold t; field_simp
  have ht : t ≠ 1 := by
    intro h
    rw [hy',h] at h2
    have hp := sq_pos_of_ne_zero hu
    nlinarith
  have hd : d = t*(4-t)/(2*(t-1)) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht))).mpr
    have H : u^2*(d*(2*(t-1))-t*(4-t)) = 0 := by
      rw [hy'] at h2
      linear_combination -3 * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (pow_ne_zero 2 hu))
  change e = -(y*(t-2)*(t^2-2*t+4))/(2*(t-1)^2)
  rw [h3,hy',hd]
  field_simp [sub_ne_zero.mpr ht]
  <;> ring

theorem riccati_above_line {F : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hR : ∀ u, deriv F u = R u (F u))
    (hTail : ∀ᶠ u in atTop, 2*u < F u) {x : ℝ} (hx : 0<x) : 2*x<F x := by
  by_contra! h
  obtain ⟨b,hb,hFb⟩ := (hTail.and (eventually_gt_atTop x)).exists
  let G := fun z => F z-2*z
  have hG : Differentiable ℝ G := (hs.differentiable (by simp)).sub (differentiable_id.const_mul 2)
  refine no_upcrossing hG.continuous hFb (sub_nonpos.mpr h) (sub_pos.mpr hb) ?_ hG
  intro u hu h0
  have H := ((hs.differentiable (by simp) u).hasDerivAt).sub ((hasDerivAt_id u).const_mul 2)
  change HasDerivAt G _ u at H
  have he : F u = 2*u := sub_eq_zero.mp h0
  rw [H.deriv,hR,he]
  simp [R]

#print axioms riccati_second
#print axioms riccati_third
#print axioms riccati_curvature_root
end XuSchwarz
