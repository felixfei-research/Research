import LuRowlettActualClassicalGradientPairing
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem localZeroExtensionLpIntegrable (Y:AnnularScalarL2) (a:ℂ) (R:ℝ)
    (hU:ball a R⊆annulus):Integrable ((ball a R).indicator (fun w=>Y w)) (volume:Measure ℂ) := by
  rw [integrable_indicator_iff isOpen_ball.measurableSet]
  exact ((integrable_indicator_iff annulusMeasurable).mp (actualZeroExtensionIntegrable Y)).mono_set hU

theorem localZeroExtensionDerivativeIntegrable (W:ℂ→ℝ)
    (hW:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W) (a:ℂ) (R:ℝ) (e:ℂ) :
    Integrable ((ball a R).indicator (complexPartial W e)) (volume:Measure ℂ) := by
  rw [integrable_indicator_iff isOpen_ball.measurableSet]
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall a R)
    (complexPartialContDiff W e hW).continuous.continuousOn).mono_set ball_subset_closedBall

theorem mollificationLocalIntegral (F:ℂ→ℝ) (g:ℂ→ℝ) (U:Set ℂ) (hU:MeasurableSet U) (x:ℂ):
    actualMollification (U.indicator F) g x=∫ w in U,F w*g (x-w) := by
  unfold actualMollification
  rw [convolution_def,←integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw:w∈U <;> simp [hw]

/-- The genuine L² weak gradients agree almost everywhere with the ordinary
derivatives of each local smooth Weyl representative. The proof uses
localized distribution test pairing and the actual approximate identity,
not an assumed uniqueness lemma for weak derivatives. -/
theorem actualLocalWeakGradient (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (W:ℂ→ℝ) (hW:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W)
    (a:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall a (3*R)⊆annulus)
    (hWe:W=ᶠ[ae (volume.restrict (ball a R))] (fun w=>Y w)) :
    (fun w=>V.1 w)=ᶠ[ae (volume.restrict (ball a R))] complexPartial W 1 ∧
    (fun w=>V.2 w)=ᶠ[ae (volume.restrict (ball a R))] complexPartial W Complex.I := by
  have hU:ball a R⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hgen:∀ (v:AnnularScalarL2) (e:ℂ),
      (∀ g:ℂ→ℝ,ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g→HasCompactSupport g→tsupport g⊆ball a R→
        (∫ w in ball a R,v w*g w)=(∫ w in ball a R,complexPartial W e w*g w))→
      (fun w=>v w)=ᶠ[ae (volume.restrict (ball a R))] complexPartial W e:=by
    intro v e hp
    let F:=(ball a R).indicator (fun w=>v w)
    let G:=(ball a R).indicator (complexPartial W e)
    have hF:=actualMollificationApproxAE F (localZeroExtensionLpIntegrable v a R hU).locallyIntegrable
    have hG:=actualMollificationApproxAE G (localZeroExtensionDerivativeIntegrable W hW a R e).locallyIntegrable
    filter_upwards [ae_restrict_of_ae hF,ae_restrict_of_ae hG,ae_restrict_mem isOpen_ball.measurableSet] with x hxF hxG hx
    have hEq:∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,actualMollification F (approximateKernel r) x=
        actualMollification G (approximateKernel r) x:=by
      have hpos:0<R-dist x a:=sub_pos.mpr (mem_ball.mp hx)
      filter_upwards [positiveRadiusTendsto.eventually_lt_const hpos] with r hr
      let g:=fun w=>approximateKernel r (x-w)
      have hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g:=(positiveRadiusBump r).contDiff_normed.comp (contDiff_const.sub contDiff_id)
      have hgc:HasCompactSupport g:=(positiveRadiusBump r).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
      have hbs:tsupport (approximateKernel r)⊆closedBall 0 r.val:=by
        rw [show approximateKernel r=(positiveRadiusBump r).normed volume from rfl,(positiveRadiusBump r).tsupport_normed_eq];rfl
      have hgs:tsupport g⊆ball a R:=(translatedKernelSupport _ x r.val hbs).trans (fun w hw=>by
        rw [mem_ball]; exact (dist_triangle w x a).trans_lt (by linarith [mem_closedBall.mp hw]))
      rw [mollificationLocalIntegral _ _ _ isOpen_ball.measurableSet,mollificationLocalIntegral _ _ _ isOpen_ball.measurableSet]
      exact hp g hg hgc hgs
    have he:F x=G x:=tendsto_nhds_unique hxF (hxG.congr' (hEq.mono (fun _ hr=>hr.symm)))
    simpa [F,G,hx] using he
  refine ⟨hgen V.1 1 ?_,hgen V.2 Complex.I ?_⟩
  · intro g hg hgc hgs
    exact (actualLocalClassicalDerivativePairing Y V hweak W hW a R hR hA hWe g hg hgc hgs).1
  · intro g hg hgc hgs
    exact (actualLocalClassicalDerivativePairing Y V hweak W hW a R hR hA hWe g hg hgc hgs).2

#print axioms actualLocalWeakGradient
end
end LuRowlettLogPotential
