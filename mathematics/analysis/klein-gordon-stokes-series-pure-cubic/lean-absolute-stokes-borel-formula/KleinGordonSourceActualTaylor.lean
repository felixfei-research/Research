import KleinGordonActualLateralBorelJump

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1300000

theorem nonlinear_source_at_zero (c : ℕ→ℂ) (u : ℂ→Wiener) :
    nonlinearAnalyticSource c u 0=0 := by
  unfold nonlinearAnalyticSource
  rw [show (fun j=>if 3≤j ∧ Odd j then c j • analyticBorelFold u j 0 else 0)=(fun _ : ℕ=> (0:Wiener)) by
    funext j
    split_ifs with hj
    · obtain ⟨k,rfl⟩ : ∃ k:ℕ,j=k+2 := ⟨j-2,by omega⟩
      simp [analyticBorelFold]
    · rfl]
  simp

theorem actual_source_germ_overlap (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) =ᶠ[nhds 0] (sourceWienerSeries c).sum := by
  obtain ⟨R,hR,hUr,hGr⟩ := actual_source_common_radius c C q hC hq hc
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  have hnear : ∀ᶠ p : ℂ in nhds 0, ‖p‖<firstOddResonance ∧ ‖p‖<1/R := by
    have h1 : (0:ℂ)∈{p : ℂ | ‖p‖<firstOddResonance} := by simp;linarith [firstOddResonance_range.1]
    have h2 : (0:ℂ)∈{p : ℂ | ‖p‖<1/R} := by simp;positivity
    have h1' : ∀ᶠ p : ℂ in nhds 0,‖p‖<firstOddResonance := (continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds h1
    have h2' : ∀ᶠ p : ℂ in nhds 0,‖p‖<1/R := (continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds h2
    exact h1'.and h2' 
  filter_upwards [hnear,diskExtendedBorel_germ_overlap c C q hc3 hC hq hc] with z hz he
  have hnorm : ENNReal.ofReal ‖z‖<ENNReal.ofReal (1/R) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hz.2
  have hUb : z∈EMetric.ball 0 (actualWienerSeries c).radius := by rw [EMetric.mem_ball,edist_dist,dist_zero_right];exact hnorm.trans_le hUr
  have hGb : z∈EMetric.ball 0 (sourceWienerSeries c).radius := by rw [EMetric.mem_ball,edist_dist,dist_zero_right];exact hnorm.trans_le hGr
  apply Subtype.ext
  funext n
  have hT := actual_wiener_mode_equation c hc3 z n hUb hGb
  by_cases hz0 : z=0
  · subst z
    rw [nonlinear_source_at_zero]
    change (0:ℂ)=(sourceWienerSeries c).sum 0 n
    have hS := wienerSeries_mode_hasSum (borelSource c (constructedBorel c)) 0 n hGb
    have hZ : (fun m=> (0:ℂ)^m*borelSource c (constructedBorel c) m n) = (fun _=> (0:ℂ)) := by
      funext m
      cases m with
      | zero => rw [borelSource_initial_zero c _ 0 (by omega)];simp
      | succ m => simp
    rw [hZ] at hS
    exact (hasSum_zero.unique hS)
  · have hD : z∈FirstOpenDomain := Or.inr hz.1
    have hf := actual_domain_mode_eq c C q hc3 hC hq hc z hD hz0 n
    change (z^2-((n:ℂ)^2-1))*diskExtendedBorel c C q hc3 hC hq hc z n=nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) z n at hf
    nth_rw 1 [he] at hf
    exact hf.symm.trans hT

theorem actual_source_analytic_on_domain (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    AnalyticOnNhd ℂ (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) FirstOpenDomain := by
  intro z hz
  by_cases hn : z=0
  · subst z
    obtain ⟨R,hR,_,hGr⟩ := actual_source_common_radius c C q hC hq hc
    have hr : 0<(sourceWienerSeries c).radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0<1/R)) hGr
    exact ((sourceWienerSeries c).hasFPowerSeriesOnBall hr).analyticAt.congr (actual_source_germ_overlap c C q hc3 hC hq hc).symm
  · exact actual_full_source_analyticAt_nonzero c C q hc3 hC hq hc z hz hn

end KGActual
#print axioms KGActual.actual_source_germ_overlap
#print axioms KGActual.actual_source_analytic_on_domain
