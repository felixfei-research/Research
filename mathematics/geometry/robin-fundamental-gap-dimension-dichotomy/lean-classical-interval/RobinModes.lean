import RobinBranches

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace RobinInterval

abbrev interval : Set ℝ := Icc (-1) 1

structure ClassicalMode (η lam : ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  ode : ∀ x∈interval, deriv (deriv u) x = -lam*u x
  right : deriv u 1 = -η*u 1
  left : deriv u (-1) = η*u (-1)
  nonzero : ∃ x∈interval, u x ≠ 0

def ClassicalEigenvalue (η lam : ℝ) : Prop := ∃ u, ClassicalMode η lam u

theorem C2_derivatives {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  exact ⟨hu.differentiable (by decide),
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) u from hu)).2.2.differentiable (by decide)⟩

theorem constant_on_interval_of_derivative_zero {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (h : ∀ x∈interval, deriv u x=0) : ∀ x∈interval, u x=u 0 := by
  have h0 : (0:ℝ)∈interval := by norm_num [interval]
  have hC : Convex ℝ interval := convex_Icc _ _
  have huM := monotoneOn_of_deriv_nonneg hC hu.continuous.continuousOn hu.differentiableOn
    (fun x hx => (ge_of_eq (h x (interior_subset hx))))
  have huA := antitoneOn_of_deriv_nonpos hC hu.continuous.continuousOn hu.differentiableOn
    (fun x hx => (le_of_eq (h x (interior_subset hx))))
  intro x hx
  rcases le_total x 0 with e|e
  · exact le_antisymm (huM hx h0 e) (huA hx h0 e)
  · exact le_antisymm (huA h0 hx e) (huM h0 hx e)

def sinusoid (r A B x : ℝ) : ℝ := A*cos (r*x)+B*sin (r*x)

theorem sinusoid_smooth (r A B : ℝ) : ContDiff ℝ 2 (sinusoid r A B) :=
  (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id)))

theorem sinusoid_deriv (r A B x : ℝ) :
    HasDerivAt (sinusoid r A B) (r*(-A*sin (r*x)+B*cos (r*x))) x := by
  have hx := (hasDerivAt_id x).const_mul r
  have h1 := ((hasDerivAt_cos (r*x)).comp x hx).const_mul A
  have h2 := ((hasDerivAt_sin (r*x)).comp x hx).const_mul B
  convert h1.add h2 using 1
  simp only [id_eq,Function.comp_apply,mul_one]
  ring

theorem sinusoid_ode (r A B x : ℝ) :
    deriv (deriv (sinusoid r A B)) x = -r^2*sinusoid r A B x := by
  have hf := funext fun t => (sinusoid_deriv r A B t).deriv
  rw [hf]
  have hx := (hasDerivAt_id x).const_mul r
  have h1 := ((hasDerivAt_sin (r*x)).comp x hx).const_mul (-A)
  have h2 := ((hasDerivAt_cos (r*x)).comp x hx).const_mul B
  have h := ((h1.add h2).const_mul r).deriv
  change deriv (fun x => r*(-A*sin (r*x)+B*cos (r*x))) x = _ at h
  rw [h]
  simp only [id_eq,Function.comp_apply,mul_one,sinusoid]
  ring

theorem mode_sinusoid {η r : ℝ} (hr : 0<r) {u : ℝ → ℝ} (hu : ClassicalMode η (r^2) u) :
    let f := sinusoid r (u 0) (deriv u 0/r)
    ∀ x∈interval, u x=f x ∧ deriv u x=deriv f x := by
  let f := sinusoid r (u 0) (deriv u 0/r)
  let v := u-f
  let E := fun x => (deriv v x)^2+r^2*(v x)^2
  have hf : ContDiff ℝ 2 f := sinusoid_smooth _ _ _
  have hv : ContDiff ℝ 2 v := hu.smooth.sub hf
  have ⟨hD,hDD⟩ := C2_derivatives hv
  have Eder (x : ℝ) : HasDerivAt E
      (2*deriv v x*deriv (deriv v) x+r^2*(2*v x*deriv v x)) x := by
    have T := (((hDD x).hasDerivAt.pow 2).add (((hD x).hasDerivAt.pow 2).const_mul (r^2)))
    convert T using 1
    skip
    norm_num
  have vv (x : ℝ) : deriv v x = deriv u x-deriv f x :=
    (((C2_derivatives hu.smooth).1 x).hasDerivAt.sub ((C2_derivatives hf).1 x).hasDerivAt).deriv
  have vo (x : ℝ) (hx : x∈interval) : deriv (deriv v) x = -r^2*v x := by
    rw [funext vv]
    have H := (((C2_derivatives hu.smooth).2 x).hasDerivAt.sub ((C2_derivatives hf).2 x).hasDerivAt).deriv
    change deriv (fun y => deriv u y-deriv f y) x = _ at H
    rw [H,hu.ode x hx,sinusoid_ode]
    change -r^2*u x- -r^2*f x = -r^2*(u x-f x)
    ring
  have hE (x : ℝ) (hx : x∈interval) : deriv E x=0 := by rw [(Eder x).deriv,vo x hx]; ring
  have h0 : E 0 = 0 := by
    have A : f 0 = u 0 := by simp [f,sinusoid]
    have B : deriv f 0 = deriv u 0 := by
      rw [(sinusoid_deriv r (u 0) (deriv u 0/r) 0).deriv]
      simp
      field_simp [hr.ne']
    unfold E
    rw [vv,B]
    change (deriv u 0-deriv u 0)^2+r^2*(u 0-f 0)^2 = 0
    simp [A]
  change ∀ x∈interval, u x=f x ∧ deriv u x=deriv f x
  intro x hx
  have H := (constant_on_interval_of_derivative_zero (fun x => (Eder x).differentiableAt) hE x hx).trans h0
  have H1 : deriv v x=0 := by
    change (deriv v x)^2+r^2*(v x)^2=0 at H
    nlinarith [sq_nonneg (r*v x)]
  have H2 : v x=0 := by
    change (deriv v x)^2+r^2*(v x)^2=0 at H
    have H' : (r*v x)^2=0 := by rw [H1] at H; nlinarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp H')).resolve_left hr.ne'
  constructor
  · exact sub_eq_zero.mp H2
  · exact sub_eq_zero.mp ((vv x).symm.trans H1)

#print axioms mode_sinusoid
end RobinInterval
