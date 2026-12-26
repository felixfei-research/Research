import KleinGordonSlitRealIdentity

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000

/-- The actual nonlinear source satisfies the logarithmic-path Volterra
equation on the full first slit chart, on both banks. The change from radial
to the short winding path is justified by holomorphic uniqueness, not by
an a priori bound on the field near the resonance. -/
theorem actual_slit_log_identity (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : ℝ) (hR : 0<R) (hR1 : R<1/2) (w : ℂ) (hw : w∈resonanceLogStrip R) :
    nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) (resonancePoint w)=
      slitKnownForcing c C q hc3 hC hq hc R (resonancePoint w)+
      logSlitVolterraIntegral c C q hc3 hC hq hc R w := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let B := slitKnownForcing c C q hc3 hC hq hc R
  let J := logSlitVolterraIntegral c C q hc3 hC hq hc R
  let D := resonanceLogStrip R
  let f : ℂ→Wiener := fun w=>G (resonancePoint w)
  let g : ℂ→Wiener := fun w=>B (resonancePoint w)+J w
  have hRμ : R<firstOddResonance := by linarith [firstOddResonance_range.1]
  have hf : AnalyticOnNhd ℂ f D := by
    intro w hw
    obtain ⟨hd,h0⟩ := resonancePoint_domain R hR hRμ w hw
    have hG : AnalyticAt ℂ G (resonancePoint w) := actual_full_source_analyticAt_nonzero c C q hc3 hC hq hc _ hd h0
    exact hG.comp (resonancePoint_analytic w)
  have hB := actual_slitKnownForcing_analytic c C q hc3 hC hq hc R hR hR1
  have hJ := logSlitVolterraIntegral_analytic c C q hc3 hC hq hc R hR hR1
  have hg : AnalyticOnNhd ℂ g D := by
    intro w hw
    have hm : resonancePoint w∈Metric.ball (firstOddResonance:ℂ) R := by
      rw [Metric.mem_ball,dist_eq_norm,resonancePoint_dist]
      exact resonanceLogStrip_exp_bound R hR w hw
    exact ((hB _ hm).comp (resonancePoint_analytic w)).add (hJ _ hw)
  have hw0 : logBase R∈D := resonanceLogStrip_real_base R hR
  have hclosure : logBase R ∈ closure ({z | f z = g z} \ {logBase R}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x := Real.log (R/2)-ε/2
    have hx : x<Real.log R := by
      have hbase := Real.log_lt_log (by positivity : 0<R/2) (by linarith : R/2<R)
      dsimp [x];linarith
    refine ⟨(x:ℂ),?_,?_⟩
    · constructor
      · exact actual_slit_log_identity_real c C q hc3 hC hq hc R hR hR1 x hx
      · change (x:ℂ)≠logBase R
        unfold logBase
        intro h
        have hr := congrArg Complex.re h
        simp only [Complex.ofReal_re] at hr
        dsimp [x] at hr
        linarith
    · rw [dist_eq_norm,logBase,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      dsimp [x]
      rw [show Real.log (R/2)-(Real.log (R/2)-ε/2)=ε/2 by ring,abs_of_pos (by positivity)]
      linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg (resonanceLogStrip_convex R).isPreconnected hw0 hclosure hw

end KGActual
#print axioms KGActual.actual_slit_log_identity
