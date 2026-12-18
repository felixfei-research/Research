import RobinModes

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace RobinInterval

theorem mode_nonpositive_only_neumann {η lam : ℝ} (hη : 0≤η) (hLam : lam≤0)
    {u : ℝ → ℝ} (h : ClassicalMode η lam u) : lam=0 ∧ η=0 := by
  let F := fun x => (u x)^2
  have ⟨du,ddu⟩ := C2_derivatives h.smooth
  have hF (x : ℝ) : HasDerivAt F (2*u x*deriv u x) x := by
    simpa using (du x).hasDerivAt.pow 2
  have hF' : deriv F = fun x => 2*u x*deriv u x := funext fun x => (hF x).deriv
  have hDD (x : ℝ) : HasDerivAt (deriv F)
      (2*(deriv u x)^2+2*u x*deriv (deriv u) x) x := by
    rw [hF']
    have H := (((du x).hasDerivAt.const_mul 2).mul (ddu x).hasDerivAt)
    convert H using 1
    ring
  have hleft : 0≤deriv F (-1) := by
    rw [(hF (-1)).deriv,h.left]
    nlinarith [mul_nonneg hη (sq_nonneg (u (-1)))]
  have hright : deriv F 1≤0 := by
    rw [(hF 1).deriv,h.right]
    nlinarith [mul_nonneg hη (sq_nonneg (u 1))]
  have hm : MonotoneOn (deriv F) interval := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hDD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hDD x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hDD x).deriv,h.ode x (interior_subset hx)]
      nlinarith [sq_nonneg (deriv u x),mul_nonneg (neg_nonneg.mpr hLam) (sq_nonneg (u x))]
  have eL : (-1:ℝ)∈interval := by norm_num [interval]
  have eR : (1:ℝ)∈interval := by norm_num [interval]
  have e0 : (0:ℝ)∈interval := by norm_num [interval]
  have hZ (x : ℝ) (hx : x∈interval) : deriv F x=0 :=
    le_antisymm ((hm hx eR hx.2).trans hright) (hleft.trans (hm eL hx hx.1))
  have hconst := constant_on_interval_of_derivative_zero (fun x => (hF x).differentiableAt) hZ
  obtain ⟨x,hx,hn⟩ := h.nonzero
  have hup (r : ℝ) (hr : r∈interval) : 0<(u r)^2 := by
    change 0<F r
    rw [hconst r hr,← hconst x hx]
    exact sq_pos_of_ne_zero hn
  have hE : deriv F =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with x hx
    exact hZ x (Ioo_subset_Icc_self hx)
  have hK : deriv (deriv F) 0 = 0 := hE.deriv_eq.trans (deriv_const _ _)
  rw [(hDD 0).deriv,h.ode 0 e0] at hK
  have hLam' : lam=0 := by
    by_contra! H
    have hl : lam<0 := lt_of_le_of_ne hLam H
    nlinarith only [hK,sq_nonneg (deriv u 0),mul_pos (neg_pos.mpr hl) (hup 0 e0)]
  have hnη : η=0 := by
    by_contra! H
    have hp : 0<η := lt_of_le_of_ne hη (Ne.symm H)
    have h0 := hZ 1 eR
    rw [(hF 1).deriv,h.right] at h0
    nlinarith only [h0,mul_pos hp (hup 1 eR)]
  exact ⟨hLam',hnη⟩

theorem neumann_zero_mode : ClassicalEigenvalue 0 0 := by
  refine ⟨fun _ => 1,contDiff_const, ?_,?_,?_,?_⟩
  · intro x hx; simp
  · simp
  · simp
  · exact ⟨0,by norm_num [interval]⟩

theorem even_sinusoid_eigenvalue {η r : ℝ} (hr : 0<r) (heq : r*sin r=η*cos r) :
    ClassicalEigenvalue η (r^2) := by
  let u := sinusoid r 1 0
  have E (x : ℝ) : u x=cos (r*x) := by simp [u,sinusoid]
  have D (x : ℝ) : deriv u x = -r*sin (r*x) := by
    rw [(sinusoid_deriv r 1 0 x).deriv]; ring
  refine ⟨u,sinusoid_smooth _ _ _,fun x _ => sinusoid_ode _ _ _ _,?_,?_,?_⟩
  · rw [D,E,mul_one,neg_mul,heq]; ring
  · rw [D,E,mul_neg_one,sin_neg,cos_neg]
    linear_combination heq
  · exact ⟨0,by norm_num [interval],by simp [E]⟩

theorem odd_sinusoid_eigenvalue {η r : ℝ} (hr : 0<r) (heq : -r*cos r=η*sin r) :
    ClassicalEigenvalue η (r^2) := by
  let u := sinusoid r 0 1
  have E (x : ℝ) : u x=sin (r*x) := by simp [u,sinusoid]
  have D (x : ℝ) : deriv u x = r*cos (r*x) := by
    rw [(sinusoid_deriv r 0 1 x).deriv]; ring
  refine ⟨u,sinusoid_smooth _ _ _,fun x _ => sinusoid_ode _ _ _ _,?_,?_,?_⟩
  · rw [D,E,mul_one]
    linear_combination -heq
  · rw [D,E,mul_neg_one,sin_neg,cos_neg]
    linear_combination -heq
  · let x := min (1:ℝ) (π/(2*r))
    have hx : 0 < x := lt_min zero_lt_one (div_pos Real.pi_pos (by positivity))
    refine ⟨x,⟨by linarith,min_le_left _ _⟩,?_⟩
    rw [E]
    have hxp : r*x ≤ π/2 := by
      have he := (le_div_iff₀ (show 0<2*r by positivity)).mp (min_le_right (1:ℝ) (π/(2*r)))
      change x*(2*r) ≤ π at he
      nlinarith only [he]
    exact (sin_pos_of_pos_of_lt_pi (mul_pos hr hx) (hxp.trans_lt (by linarith [Real.pi_pos]))).ne'

theorem mode_secular {η r : ℝ} (hr : 0<r) {u : ℝ → ℝ} (h : ClassicalMode η (r^2) u) :
    r*sin r=η*cos r ∨ -r*cos r=η*sin r := by
  let A := u 0
  let B := deriv u 0/r
  let f := sinusoid r A B
  have hr1 := mode_sinusoid hr h 1 (by norm_num [interval])
  have hl1 := mode_sinusoid hr h (-1) (by norm_num [interval])
  change u 1=f 1 ∧ deriv u 1=deriv f 1 at hr1
  change u (-1)=f (-1) ∧ deriv u (-1)=deriv f (-1) at hl1
  have R := h.right
  have L := h.left
  rw [hr1.1,hr1.2,(sinusoid_deriv r A B 1).deriv] at R
  rw [hl1.1,hl1.2,(sinusoid_deriv r A B (-1)).deriv] at L
  simp only [mul_one,mul_neg_one,sin_neg,cos_neg,f,sinusoid] at R L
  have hA : A * (r*sin r-η*cos r)=0 := by linear_combination (L-R)/2
  have hB : B * (-r*cos r-η*sin r)=0 := by linear_combination -(R+L)/2
  by_cases hAz : A=0
  · have hBz : B≠0 := by
      intro hz
      obtain ⟨x,hx,hn⟩ := h.nonzero
      have H := (mode_sinusoid hr h x hx).1
      change u x=f x at H
      simp [f,sinusoid,hAz,hz] at H
      exact hn H
    exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hBz))
  · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left hAz))

#print axioms mode_secular
#print axioms mode_nonpositive_only_neumann
end RobinInterval
