import KleinGordonCircleBessel

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

/-- Full disk derivative bound from any positive simultaneous lower distance to the two real poles. -/
theorem actual_source_two_pole_deriv_log (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ B : ℝ,0≤B ∧ ∀ z : ℂ, ‖z‖<firstOddResonance→∀ d : ℝ, 0<d→ d≤‖z-(firstOddResonance:ℂ)‖→d≤‖z+(firstOddResonance:ℂ)‖→
      ‖deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z‖ ≤
        B*(1+|Real.log d|) := by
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
  intro z hz d hpos hdPlus hdMinus
  have hNear (w:ℂ) (hw : ‖w‖=‖z‖) (hn : ‖w-μ‖<r) (hδ : d≤‖w-μ‖) :
      ‖deriv G w‖≤B*(1+|Real.log d|) := by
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
    have hp1 : d<1 := hδ.trans_lt hδ1
    rw [abs_of_neg (Real.log_neg hδp hδ1),abs_of_neg (Real.log_neg hpos hp1)]
    linarith [Real.log_le_log hpos hδ]
  by_cases hnear : ‖z-μ‖<r
  · exact hNear z rfl hnear hdPlus
  · by_cases hn : ‖z+μ‖<r
    · rw [←actual_source_deriv_even_norm c C q hc3 hC hq hc z (Or.inr hz)]
      apply hNear (-z) (norm_neg z)
      · simpa only [show -z-μ= -(z+μ) by ring,norm_neg] using hn
      · simpa only [show -z-μ= -(z+μ) by ring,norm_neg] using hdMinus
    · have hzK : z∈K := ⟨hz.le,le_of_not_gt hnear,le_of_not_gt hn⟩
      exact (hM z hzK).trans ((le_max_left M 0).trans ((le_max_left _ L).trans (le_mul_of_one_le_right hB (by linarith [abs_nonneg (Real.log d)]))))

end KGActual
#print axioms KGActual.actual_source_two_pole_deriv_log
