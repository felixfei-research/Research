import ActualWalkerDrift

open Real Set Filter Function
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

theorem TricomiProfile.deriv_tail_positive {H : ℝ → ℝ} (E : TricomiProfile H) :
    (∀ᶠ r in atTop, 0 < deriv H r) ∧ (∀ᶠ r in atTop, 0 < deriv H (-r)) := by
  obtain ⟨p,n,hp,hn,hpos,hneg⟩ := E.branches
  let P := fun q => posA q/2-3*q*deriv posA q
  let N := fun q => (3+5/2*q)*negA q+3*q^2*deriv negA q
  have hPC : Continuous P :=
    (posA_smooth.continuous.div_const 2).sub
      ((continuous_const.mul continuous_id).mul (contDiff_infty_iff_deriv.mp posA_smooth).2.continuous)
  have hNC : Continuous N :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul negA_smooth.continuous).add
      ((continuous_const.mul (continuous_id.pow 2)).mul (contDiff_infty_iff_deriv.mp negA_smooth).2.continuous)
  have hpq : 0 < P 0 := by norm_num [P,posA_zero]
  have hnq : 0 < N 0 := by norm_num [N,negA_zero]
  have hposq := (hPC.continuousAt.tendsto.comp qarg_tendsto).eventually_const_lt hpq
  have hnegq := (hNC.continuousAt.tendsto.comp qarg_tendsto).eventually_const_lt hnq
  constructor
  · filter_upwards [hposq,eventually_gt_atTop (0:ℝ)] with r hP hr
    have HD : HasDerivAt H _ r := ((hasDerivAt_posH hr).const_mul p).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with x hx using hpos x hx)
    have hc : 0<cp := by unfold cp; positivity
    rw [HD.deriv]
    exact mul_pos hp (mul_pos (mul_pos hc (rpow_pos_of_pos hr _)) hP)
  · filter_upwards [hnegq,eventually_gt_atTop (0:ℝ)] with r hN hr
    have HD : HasDerivAt (fun x => H (-x)) _ r := ((hasDerivAt_negHRadius hr).const_mul n).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with x hx using hneg x hx)
    have HH := HD.deriv
    rw [deriv_comp_neg] at HH
    have HE := congrArg Neg.neg HH
    simp only [neg_neg,mul_neg] at HE
    have hc : 0<cn := by unfold cn; positivity
    rw [HE]
    exact mul_pos hn (mul_pos (div_pos (mul_pos hc (mul_pos (rpow_pos_of_pos hr _) (exp_pos _)))
      (mul_pos hr (qarg_pos hr))) hN)

theorem scalar_ode_monotone_from_branches {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H)
    (hP : ∀ x, 0<H x) (hO : scalarODE H) (profile : TricomiProfile H) :
    Monotone H := by
  obtain ⟨hR,hL⟩ := profile.deriv_tail_positive
  have hD := (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)
  have posR (u : ℝ) (hu : 0<u) : 0<deriv H u := by
    by_contra! h
    obtain ⟨b,hb,hHb⟩ := ((eventually_gt_atTop u).and hR).exists
    refine no_upcrossing hD.continuous hb h hHb ?_ hD
    intro r hr hz
    rw [hO,hz,mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) (hu.trans_le hr.1)) (hP r))
  have h0 : 0 ≤ deriv H 0 := by
    by_contra! h
    have hh := hD.continuous.continuousAt.tendsto.eventually_lt_const h
    obtain ⟨r,hr,hhr⟩ := ((eventually_nhdsWithin_of_eventually_nhds hh : ∀ᶠ x in 𝓝[>] (0:ℝ), deriv H x < 0).and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0)).exists
    exact (not_lt_of_ge (posR r hhr).le) hr
  apply monotone_of_deriv_nonneg (hs.differentiable (by simp))
  intro u
  rcases lt_trichotomy u 0 with hu|hu|hu
  · let F := fun r => deriv H (-r)
    have hF : Differentiable ℝ F := hD.comp differentiable_neg
    by_contra! h
    have ha : F (-u) ≤ 0 := by simpa [F] using h.le
    obtain ⟨b,hb,hFb⟩ := ((eventually_gt_atTop (-u)).and hL).exists
    refine no_upcrossing hF.continuous hb ha hFb ?_ hF
    intro r hr hz
    have hneg : -r < 0 := by have HH := hr.1; linarith
    change deriv H (-r)=0 at hz
    unfold F
    rw [deriv_comp_neg,hO,hz,mul_zero,zero_sub,neg_neg]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hneg) (hP (-r))
  · simpa [hu] using h0
  · exact (posR u hu).le

theorem actual_xu_schwarz_printed_eq5 {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H)
    (hP : ∀ x, 0<H x) (hO : scalarODE H) (profile : TricomiProfile H)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (v w : ℝ) :
    actualPairSlope H (a+b) (v+w) < actualPairSlope H a v + actualPairSlope H b w := by
  have hm := scalar_ode_monotone_from_branches hs hP hO profile
  have hD := hs.differentiable (by simp)
  have hHd := scalar_ode_Hprime_positive hs hP hm hO
  rw [pair_slope_formula hD hHd ha,pair_slope_formula hD hHd hb,
    pair_slope_formula hD hHd (add_pos ha hb)]
  exact actual_xu_schwarz_slope_strict hs hP hm hO profile ha hb v w

theorem actual_xu_schwarz_printed_triple_drift {H : ℝ → ℝ} (hs : ContDiff ℝ ∞ H)
    (hP : ∀ x, 0<H x) (hO : scalarODE H) (profile : TricomiProfile H)
    {N : ℕ} (hN : 3≤N) (x v : Fin N → ℝ) (hx : StrictMono x) :
    0 < signedTripleSum N x v (fun a u => (actualPairSlopeTwo H a u)⁻¹) :=
  actual_xu_schwarz_strict_triple_drift hs hP (scalar_ode_monotone_from_branches hs hP hO profile)
    hO profile hN x v hx

#print axioms actual_xu_schwarz_printed_eq5
#print axioms actual_xu_schwarz_printed_triple_drift
end XuSchwarz
