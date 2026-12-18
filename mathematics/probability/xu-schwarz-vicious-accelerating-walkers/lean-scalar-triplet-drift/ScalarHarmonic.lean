import StrictPerspective

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def scalarODE (H : ℝ → ℝ) : Prop :=
  ∀ u, deriv (deriv H) u = (2/3)*u^2*deriv H u-(1/3)*u*H u

theorem scalar_ode_Hprime_positive {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H)
    (hP : ∀ x, 0<H x) (hm : Monotone H) (hO : scalarODE H) (u : ℝ) :
    0 < deriv H u := by
  have hn (x : ℝ) : 0≤deriv H x := hm.deriv_nonneg
  by_contra! h
  have hz : deriv H u = 0 := le_antisymm h (hn u)
  have hmin : IsLocalMin (deriv H) u :=
    EventuallyLE.isLocalMin (f := fun _ => (0:ℝ)) (Eventually.of_forall hn) hz.symm isLocalMin_const
  have E := hmin.deriv_eq_zero
  have hu : u=0 := by
    have HH := hO u
    rw [hz,E] at HH
    simp only [mul_zero,zero_sub] at HH
    exact (mul_eq_zero.mp (show (1/3:ℝ)*u*H u=0 by linarith)).resolve_right (hP u).ne'
      |> (fun H => (mul_eq_zero.mp H).resolve_left (by norm_num))
  subst u
  let K := deriv (deriv H)
  have HD : HasDerivAt K (-(H 0)/3) 0 := by
    have hH := (hs.differentiable (by simp) 0).hasDerivAt
    have hD := ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) 0).hasDerivAt
    have hId := hasDerivAt_id (0:ℝ)
    have T := (((hId.pow 2).const_mul (2/3:ℝ)).mul hD).sub (((hId.const_mul (1/3:ℝ)).mul hH))
    have hEq := funext hO
    change HasDerivAt (fun u => (2/3)*u^2*deriv H u-(1/3)*u*H u) _ 0 at T
    rw [← hEq] at T
    convert T using 1
    simp
    ring
  have hD : -(H 0)/3 < 0 := by have HH := hP 0; linarith
  have hK0 : K 0=0 := E
  have HE := (hasDerivAt_iff_tendsto_slope_left_right.mp HD).2.eventually_lt_const hD
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), K r < 0 := by
    have hm : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [hm,HE] with r hr H
    rw [slope_def_field,hK0,sub_zero,sub_zero] at H
    exact ((div_neg_iff.mp H).resolve_left (fun hp => (not_lt_of_ge hr.le) hp.2)).1
  obtain ⟨δ,hδ,hbox⟩ := Metric.mem_nhdsWithin_iff.mp hh
  have hStrict : StrictAntiOn (deriv H) (Icc 0 (δ/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (contDiff_infty_iff_deriv.mp hs).2.continuous.continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      have rpos : 0<r := hr.1
      apply hbox
      refine ⟨?_,rpos⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos rpos]
      linarith [hr.2]
  have h0 : (0:ℝ) ∈ Icc 0 (δ/2) := ⟨le_rfl,by linarith⟩
  have hδ' : δ/2 ∈ Icc 0 (δ/2) := ⟨by linarith,le_rfl⟩
  have hh := hStrict h0 hδ' (by linarith : (0:ℝ)<δ/2)
  rw [hz] at hh
  exact (not_lt_of_ge (hn (δ/2))) hh

theorem reciprocal_riccati {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H)
    (hP : ∀ x, 0<deriv H x) (hO : scalarODE H) (u : ℝ) :
    deriv (reciprocalSlope H) u = R u (reciprocalSlope H u) := by
  have d := (contDiff_infty_iff_deriv.mp hs).2
  have HD := ((hs.differentiable (by simp) u).hasDerivAt).div
    ((d.differentiable (by simp) u).hasDerivAt) (hP u).ne'
  unfold reciprocalSlope R
  have hEq : deriv (H / deriv H) u = _ := HD.deriv
  change deriv (H / deriv H) u = _
  rw [hEq,hO]
  field_simp [(hP u).ne']
  <;> ring

theorem actual_xu_schwarz_slope_strict {H : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ H) (hH : ∀ u, 0<H u) (hm : Monotone H)
    (ode : scalarODE H) (profile : TricomiProfile H)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (v w : ℝ) :
    xuSlope (reciprocalSlope H) (a+b) (v+w) <
      xuSlope (reciprocalSlope H) a v + xuSlope (reciprocalSlope H) b w := by
  let F := reciprocalSlope H
  have hD := scalar_ode_Hprime_positive hs hH hm ode
  have hF : ∀ u, 0<F u := fun u => div_pos (hH u) (hD u)
  have hS : ContDiff ℝ ∞ F := hs.div (contDiff_infty_iff_deriv.mp hs).2 (fun u => (hD u).ne')
  have hR := reciprocal_riccati hs hD ode
  have hK : ∀ x, 0<deriv (deriv F) x :=
    riccati_global_positive_curvature hS hF hR profile.above_line_atTop
      profile.right_tail_curvature profile.left_tail_curvature
  have hFD := hS.differentiable (by simp)
  have hC : ConvexOn ℝ univ F :=
    convexOn_univ_of_deriv2_nonneg hFD ((contDiff_infty_iff_deriv.mp hS).2.differentiable (by simp))
      (fun u => (hK u).le)
  have hP := derivative_positive_from_left_limit hFD hC hF profile.left_value_zero
  exact xuSlope_strict hFD hC
    (perspective_radial_sign hS hF hP hK profile.right_perspective_zero) ha hb v w

#print axioms scalar_ode_Hprime_positive
#print axioms actual_xu_schwarz_slope_strict
end XuSchwarz
