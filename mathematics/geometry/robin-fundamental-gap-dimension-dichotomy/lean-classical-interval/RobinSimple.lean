import RobinSpectral

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace RobinInterval

theorem value_deriv_energy_constant {v : ℝ → ℝ} (hd : ContDiff ℝ 2 v) (k : ℝ)
    (h : ∀ x∈interval, deriv (deriv v) x = -k*v x) (x : ℝ) (hx : x∈interval) :
    (deriv v x)^2+k*(v x)^2=(deriv v 1)^2+k*(v 1)^2 := by
  let E := fun x => (deriv v x)^2+k*(v x)^2
  have ⟨hD,hDD⟩ := C2_derivatives hd
  have Eder (x : ℝ) : HasDerivAt E
      (2*deriv v x*deriv (deriv v) x+k*(2*v x*deriv v x)) x := by
    have T := ((hDD x).hasDerivAt.pow 2).add (((hD x).hasDerivAt.pow 2).const_mul k)
    convert T using 1
    norm_num
  have e0 (x : ℝ) (hx : x∈interval) : deriv E x=0 := by rw [(Eder x).deriv,h x hx]; ring
  have he := constant_on_interval_of_derivative_zero (fun t => (Eder t).differentiableAt) e0
  exact (he x hx).trans (he 1 (by norm_num [interval])).symm

theorem mode_unique_from_right_initial {k : ℝ} (hk : 0≤k)
    {v : ℝ → ℝ} (hs : ContDiff ℝ 2 v)
    (ho : ∀ x∈interval, deriv (deriv v) x = -k*v x)
    (hV : v 1=0) (hD : deriv v 1=0) : ∀ x∈interval, v x=0 := by
  have hE (x : ℝ) (hx : x∈interval) : (deriv v x)^2+k*(v x)^2=0 := by
    rw [value_deriv_energy_constant hs k ho x hx,hV,hD,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
  have hd (x : ℝ) (hx : x∈interval) : deriv v x=0 := by
    nlinarith [hE x hx,mul_nonneg hk (sq_nonneg (v x))]
  have H := constant_on_interval_of_derivative_zero (C2_derivatives hs).1 hd
  intro x hx
  rw [H x hx,← H 1 (by norm_num [interval]),hV]

theorem mode_endpoint_nonzero {η k : ℝ} (hk : 0≤k) {u : ℝ → ℝ} (h : ClassicalMode η k u) :
    u 1 ≠ 0 := by
  intro h0
  have d0 : deriv u 1=0 := by rw [h.right,h0,mul_zero]
  obtain ⟨x,hx,H⟩ := h.nonzero
  exact H (mode_unique_from_right_initial hk h.smooth h.ode h0 d0 x hx)

theorem classical_modes_proportional {η k : ℝ} (hk : 0≤k)
    {u v : ℝ → ℝ} (hu : ClassicalMode η k u) (hv : ClassicalMode η k v) :
    ∃ c : ℝ, c≠0 ∧ ∀ x∈interval, u x=c*v x := by
  let c := u 1 / v 1
  have hV := mode_endpoint_nonzero hk hv
  have hU := mode_endpoint_nonzero hk hu
  have hc : c ≠ 0 := div_ne_zero hU hV
  let d := fun x => u x-c*v x
  have hUd := C2_derivatives hu.smooth
  have hVd := C2_derivatives hv.smooth
  have hd : ContDiff ℝ 2 d := hu.smooth.sub (contDiff_const.mul hv.smooth)
  have df (x : ℝ) : HasDerivAt d (deriv u x-c*deriv v x) x :=
    (hUd.1 x).hasDerivAt.sub ((hVd.1 x).hasDerivAt.const_mul c)
  have hD : deriv d = fun x => deriv u x-c*deriv v x := funext fun x => (df x).deriv
  have dO (x : ℝ) (hx : x∈interval) : deriv (deriv d) x=-k*d x := by
    rw [hD]
    have H := ((hUd.2 x).hasDerivAt.sub ((hVd.2 x).hasDerivAt.const_mul c)).deriv
    change deriv (fun x => deriv u x-c*deriv v x) x = _ at H
    rw [H,hu.ode x hx,hv.ode x hx]
    unfold d; ring
  have h0 : d 1=0 := by unfold d c; field_simp [hV] <;> ring
  have h1 : deriv d 1 = 0 := by
    rw [(df 1).deriv,hu.right,hv.right]
    have H : u 1-c*v 1=0 := h0
    linear_combination -η*H
  exact ⟨c,hc,fun x hx => sub_eq_zero.mp (mode_unique_from_right_initial hk hd dO h0 h1 x hx)⟩

#print axioms classical_modes_proportional
end RobinInterval
