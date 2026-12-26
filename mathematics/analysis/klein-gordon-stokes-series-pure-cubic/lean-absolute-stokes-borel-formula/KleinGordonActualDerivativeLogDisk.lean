import KleinGordonFullDiskTaylor

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem actual_source_slit_deriv_log (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ r L : ℝ,0<r ∧ r<1/2 ∧ 0≤L ∧ ∀ z : ℂ,
      ‖z-(firstOddResonance:ℂ)‖<r→ (firstOddResonance:ℂ)-z∈Complex.slitPlane→
      ‖deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z‖
         ≤L*(1+|Real.log ‖z-(firstOddResonance:ℂ)‖|) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  obtain ⟨r,hr,hr1,L,hL,hB⟩ := actual_slit_log_source_derivative_bound c C q hc3 hC hq hc
  refine ⟨r,L,hr,hr1,hL,?_⟩
  intro z hz hs
  obtain ⟨w,hw,hew⟩ := resonanceLogStrip_covers_slit r hr z hz hs
  have hdom := (resonancePoint_domain r hr (by linarith [firstOddResonance_range.1]) w hw).1
  have hG := (actual_source_analytic_on_domain c C q hc3 hC hq hc _ hdom).differentiableAt.hasDerivAt
  have hP : HasDerivAt resonancePoint (-Complex.exp w) w := by
    unfold resonancePoint
    simpa using (hasDerivAt_const w μ).sub (Complex.hasDerivAt_exp w)
  have hd := hG.scomp w hP
  have hnorm := (hB w hw).2
  change ‖deriv (G ∘ resonancePoint) w‖≤L*‖Complex.exp w‖*(1+|w.re|) at hnorm
  change HasDerivAt (G ∘ resonancePoint) ((-Complex.exp w) • deriv G (resonancePoint w)) w at hd
  rw [hd.deriv,norm_smul,norm_neg,hew] at hnorm
  have hδ : ‖Complex.exp w‖=‖z-μ‖ := by rw [←hew,resonancePoint_dist]
  have hlog : w.re=Real.log ‖z-μ‖ := by rw [←hδ,Complex.norm_exp,Real.log_exp]
  rw [hlog] at hnorm
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (Complex.exp_ne_zero w))
  simpa only [mul_comm L ‖Complex.exp w‖,mul_assoc] using hnorm

theorem actual_source_deriv_even_norm (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (z : ℂ)
    (hz : z∈FirstOpenDomain) :
    ‖deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) (-z)‖ =
    ‖deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z‖ := by
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  have hm : -z∈FirstOpenDomain := by
    rcases hz with h|h
    · left;simpa only [Complex.neg_im,neg_ne_zero] using h
    · right;simpa only [norm_neg] using h
  have hA := actual_source_analytic_on_domain c C q hc3 hC hq hc
  have hD : HasDerivAt (fun w=>G (-w)) ((-1:ℂ) • deriv G (-z)) z := by
    exact (hA (-z) hm).differentiableAt.hasDerivAt.scomp z (hasDerivAt_id z).neg
  have he : (fun w=>G (-w)) =ᶠ[nhds z] G := by
    filter_upwards [isOpen_firstOpenDomain.mem_nhds hz] with w hw
    exact (actual_source_sine_and_even c C q hc3 hC hq hc w hw).2
  have h := (hD.congr_of_eventuallyEq he.symm).deriv
  rw [h,norm_smul,norm_neg,norm_one,one_mul]

/-- Uniform radial logarithmic derivative bound on the entire first disk.
This is sufficient for a dyadic coefficient summability argument without
requiring an angular Hardy majorant. -/
theorem actual_source_radial_deriv_log (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ B : ℝ,0≤B ∧ ∀ z : ℂ, ‖z‖<firstOddResonance→
      ‖deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z‖ ≤
        B*(1+|Real.log (firstOddResonance-‖z‖)|) := by
  let μ : ℂ := (firstOddResonance:ℂ)
  let a := firstOddResonance
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  have hμnorm : ‖μ‖=a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [firstOddResonance_range.1])]
  obtain ⟨r,L,hr,hr1,hL,hbound⟩ := actual_source_slit_deriv_log c C q hc3 hC hq hc
  let K := {z:ℂ | ‖z‖≤a ∧ r≤‖z-μ‖ ∧ r≤‖z+μ‖}
  have hKclosed : IsClosed K := by
    apply IsClosed.inter
    · exact isClosed_le continuous_norm continuous_const
    · exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
  have hKcompact : IsCompact K := (isCompact_closedBall (0:ℂ) a).of_isClosed_subset hKclosed
    (fun z hz=>by rw [Metric.mem_closedBall,dist_zero_right];exact hz.1)
  have hKdom : K⊆FirstOpenDomain := by
    intro z hz
    by_cases h : z.im≠0
    · exact Or.inl h
    · right
      have hzreal : z=(z.re:ℂ) := by apply Complex.ext <;> simp_all
      have hnr : ‖z‖=|z.re| := by conv_lhs=>rw [hzreal];rw [Complex.norm_real,Real.norm_eq_abs]
      by_contra! hh
      have hEq : |z.re|=a := by rw [←hnr];exact le_antisymm hz.1 hh
      rcases abs_eq_abs.mp (show |z.re|=|a| by rw [hEq,abs_of_pos (by linarith [firstOddResonance_range.1])]) with he|he
      · have hzμ : z=μ := by rw [hzreal,he]
        have h := hz.2.1
        rw [hzμ,sub_self,norm_zero] at h
        linarith
      · have hzμ : z= -μ := by rw [hzreal,he,Complex.ofReal_neg]
        have h := hz.2.2
        rw [hzμ,neg_add_cancel,norm_zero] at h
        linarith
  have hC0 : ContinuousOn (deriv G) K := fun z hz=>
    (actual_source_analytic_on_domain c C q hc3 hC hq hc z (hKdom hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hKcompact.exists_bound_of_continuousOn hC0
  let B := max (max M 0) L
  have hB : 0≤B := (le_max_right M 0).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro z hz
  have hpos := sub_pos.mpr hz
  have hNear (w:ℂ) (hw : ‖w‖=‖z‖) (hn : ‖w-μ‖<r) :
      ‖deriv G w‖≤B*(1+|Real.log (a-‖z‖)|) := by
    have hδ : a-‖z‖≤‖w-μ‖ := by
      rw [←hw,←hμnorm]
      simpa only [norm_sub_rev] using norm_sub_norm_le μ w
    have hs : μ-w∈Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.2
      left
      rw [Complex.sub_re,Complex.ofReal_re]
      have h := Complex.re_le_norm w
      linarith
    have h := hbound w hn hs
    refine h.trans ?_
    apply mul_le_mul (le_max_right _ _) _ (by positivity) hB
    have hδp : 0<‖w-μ‖ := hpos.trans_le hδ
    have hδ1 : ‖w-μ‖<1 := by linarith
    have hp1 : a-‖z‖<1 := hδ.trans_lt hδ1
    rw [abs_of_neg (Real.log_neg hδp hδ1),abs_of_neg (Real.log_neg hpos hp1)]
    linarith [Real.log_le_log hpos hδ]
  by_cases hnear : ‖z-μ‖<r
  · exact hNear z rfl hnear
  · by_cases hn : ‖z+μ‖<r
    · rw [←actual_source_deriv_even_norm c C q hc3 hC hq hc z (Or.inr hz)]
      apply hNear (-z) (norm_neg z)
      simpa only [show -z-μ= -(z+μ) by ring,norm_neg] using hn
    · have hzK : z∈K := ⟨hz.le,le_of_not_gt hnear,le_of_not_gt hn⟩
      exact (hM z hzK).trans ((le_max_left M 0).trans ((le_max_left _ L).trans (le_mul_of_one_le_right hB (by linarith [abs_nonneg (Real.log (a-‖z‖))]))))

end KGActual
#print axioms KGActual.actual_source_slit_deriv_log
#print axioms KGActual.actual_source_radial_deriv_log
