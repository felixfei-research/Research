import LuRowlettActualGlobalWeyl
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem actualCompactClassicalIBPX (A B:ℂ→ℝ)
    (hA:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) A) (hAc:HasCompactSupport A) (hAs:tsupport A⊆annulus)
    (hB:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) B) (hBc:HasCompactSupport B) (hBs:tsupport B⊆annulus):
    (∫ w in annulus,A w*complexPartial B 1 w)= -(∫ w in annulus,complexPartial A 1 w*B w) := by
  have he:=annularTestIntegrationByPartsX (actualCompactSmoothTest A hA hAc hAs) (actualCompactSmoothTest B hB hBc hBs)
  simpa [actualCompactSmoothTest,onComplex,Function.comp_def,show ∀ w:ℂ,Complex.equivRealProdCLM.symm (w.re,w.im)=w from
    fun w=>Complex.equivRealProdCLM.symm_apply_apply w] using he

theorem actualCompactClassicalIBPY (A B:ℂ→ℝ)
    (hA:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) A) (hAc:HasCompactSupport A) (hAs:tsupport A⊆annulus)
    (hB:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) B) (hBc:HasCompactSupport B) (hBs:tsupport B⊆annulus):
    (∫ w in annulus,A w*complexPartial B Complex.I w)= -(∫ w in annulus,complexPartial A Complex.I w*B w) := by
  have he:=annularTestIntegrationByPartsY (actualCompactSmoothTest A hA hAc hAs) (actualCompactSmoothTest B hB hBc hBs)
  simpa [actualCompactSmoothTest,onComplex,Function.comp_def,show ∀ w:ℂ,Complex.equivRealProdCLM.symm (w.re,w.im)=w from
    fun w=>Complex.equivRealProdCLM.symm_apply_apply w] using he

def localCutoffBump (a:ℂ) (R:ℝ) (hR:0<R):ContDiffBump a where
  rIn:=R; rOut:=2*R; rIn_pos:=hR; rIn_lt_rOut:=by linarith

theorem actualLocalClassicalDerivativePairing (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (W:ℂ→ℝ) (hW:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W)
    (a:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall a (3*R)⊆annulus)
    (hWe:W=ᶠ[ae (volume.restrict (ball a R))] (fun w=>Y w))
    (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (hgc:HasCompactSupport g)
    (hgs:tsupport g⊆ball a R) :
    (∫ w in ball a R,V.1 w*g w)=(∫ w in ball a R,complexPartial W 1 w*g w) ∧
    (∫ w in ball a R,V.2 w*g w)=(∫ w in ball a R,complexPartial W Complex.I w*g w) := by
  let χ:=localCutoffBump a R hR
  let A:=fun w=>χ w*W w
  have hAc:HasCompactSupport A:=χ.hasCompactSupport.mono (fun w hw=>by
    change χ w*W w≠0 at hw; exact fun h=>hw (by rw [show χ w=0 from h,zero_mul]))
  have hAs:tsupport A⊆annulus:=by
    apply subset_trans _ (show closedBall a (2*R)⊆annulus from (closedBall_subset_closedBall (by linarith)).trans hA)
    rw [←show tsupport (χ:ℂ→ℝ)=closedBall a (2*R) from χ.tsupport_eq]
    apply closure_mono
    intro w hw
    exact fun h=>hw (by change χ w*W w=0; rw [show χ w=0 from h,zero_mul])
  have hAd:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) A:=χ.contDiff.mul hW
  have hU:ball a R⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hgsA:=hgs.trans hU
  have hAeq:EqOn A W (ball a R):=by
    intro w hw
    change χ w*W w=W w
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw),one_mul]
  have hAx:∀ e,EqOn (complexPartial A e) (complexPartial W e) (ball a R):=by
    intro e w hw
    have he:A=ᶠ[𝓝 w] W:=mem_of_superset (isOpen_ball.mem_nhds hw) hAeq
    exact congrArg (fun L:ℂ→L[ℝ]ℝ=>L e) he.fderiv_eq
  have hVeq:∀ e,tsupport (complexPartial g e)⊆ball a R:=fun e=>(complexPartialSupport g e).trans hgs
  have hrestrict:∀ p:ℂ→ℝ,∀ q:ℂ→ℝ,tsupport q⊆ball a R→
      (∫ w in annulus,p w*q w)=(∫ w in ball a R,p w*q w):=by
    intro p q hq
    apply setIntegral_eq_of_subset_of_ae_diff_eq_zero annulusMeasurable.nullMeasurableSet hU
    filter_upwards with w hw
    have hz:q w=0:=by by_contra hn;exact hw.2 (hq (subset_tsupport q hn))
    rw [hz,mul_zero]
  have hx:= (hweak (actualCompactSmoothTest g hg hgc hgsA)).1
  rw [scalarTestGradPairingX,scalarTestLpPairing,hrestrict _ _ (hVeq 1),hrestrict _ _ hgs] at hx
  have hy:= (hweak (actualCompactSmoothTest g hg hgc hgsA)).2
  rw [scalarTestGradPairingY,scalarTestLpPairing,hrestrict _ _ (hVeq Complex.I),hrestrict _ _ hgs] at hy
  have hxI:=actualCompactClassicalIBPX A g hAd hAc hAs hg hgc hgsA
  rw [hrestrict _ _ (hVeq 1),hrestrict _ _ hgs] at hxI
  have hyI:=actualCompactClassicalIBPY A g hAd hAc hAs hg hgc hgsA
  rw [hrestrict _ _ (hVeq Complex.I),hrestrict _ _ hgs] at hyI
  have hyA:∀ e,(∫ w in ball a R,Y w*complexPartial g e w)=∫ w in ball a R,A w*complexPartial g e w:=by
    intro e
    apply integral_congr_ae
    filter_upwards [hWe,ae_restrict_mem isOpen_ball.measurableSet] with w hw hwb
    rw [hAeq hwb,hw]
  have hD:∀ e,(∫ w in ball a R,complexPartial A e w*g w)=∫ w in ball a R,complexPartial W e w*g w:=by
    intro e
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
    rw [hAx e hw]
  rw [hyA 1,hxI,hD 1] at hx
  rw [hyA Complex.I,hyI,hD Complex.I] at hy
  exact ⟨by linarith,by linarith⟩

#print axioms actualLocalClassicalDerivativePairing
end
end LuRowlettLogPotential
