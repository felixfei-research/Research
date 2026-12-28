import LuRowlettActualMollifierApproximation
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem annularMollificationHarmonicOnBall (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (hgc:HasCompactSupport g)
    (a:ℂ) (R S:ℝ) (hS:tsupport g⊆closedBall 0 S)
    (hA:closedBall a (R+S)⊆annulus) :
    HarmonicOnNhd (actualMollification (annulus.indicator (fun w=>Y w)) g) (ball a R) := by
  let F:=annulus.indicator (fun w=>Y w)
  have hF:LocallyIntegrable F volume:=(actualZeroExtensionIntegrable Y).locallyIntegrable
  have hM:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (actualMollification F g):=hgc.contDiff_convolution_right _ hF hg
  intro x hx
  refine ⟨(hM.of_le (show (2:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞) from by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt,?_⟩
  filter_upwards [show ∀ᶠ w in 𝓝 x,w∈ball a R from isOpen_ball.mem_nhds hx] with w hw
  have hgs:tsupport (fun z=>g (w-z))⊆annulus:=
    (translatedKernelSupport g w S hS).trans (fun z hz=>hA (by
      rw [mem_closedBall] at hz ⊢; exact (dist_triangle z w a).trans (by linarith [mem_ball.mp hw])))
  rw [complexSecondPartialLaplace _ hM]
  exact (actualHarmonicMollification Y V hweak horth g hg hgc w hgs).2

/-- Local Weyl lemma on the actual annular L² residual. The representative is
a fixed smooth radial convolution divided by its positive mass; the proof
uses the genuine mollifications, exact harmonic radial reproduction,
associativity and actual Lebesgue differentiation. -/
theorem actualLocalWeyl (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (a:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall a (3*R)⊆annulus) :
    ∃ W:ℂ→ℝ,ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W ∧
      HarmonicOnNhd W (ball a R) ∧ W=ᶠ[ae (volume.restrict (ball a R))] (fun w=>Y w) := by
  let F:=annulus.indicator (fun w=>Y w)
  let g:=radialMollifier R hR
  let m:ℝ:=∫ w,g w
  have hm:0<m:=radialMollifierMassPositive R hR
  have hF:Integrable F volume:=actualZeroExtensionIntegrable Y
  have hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g:=radialMollifierSmooth R hR
  have hgc:HasCompactSupport g:=radialMollifierCompact R hR
  let G:=actualMollification F g
  have hG:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) G:=hgc.contDiff_convolution_right _ hF.locallyIntegrable hg
  have hGh:HarmonicOnNhd G (ball a R):=annularMollificationHarmonicOnBall Y V hweak horth
    g hg hgc a R R (radialMollifierSupport R hR) (fun z hz=>hA (closedBall_subset_closedBall (by linarith) hz))
  let W:=fun z=>m⁻¹*G z
  refine ⟨W,contDiff_const.mul hG,?_,?_⟩
  · intro z hz
    exact (hGh z hz).const_smul (c:=m⁻¹)
  have hA2:ball a R⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hAE:=actualMollificationApproxAE F hF.locallyIntegrable
  filter_upwards [ae_restrict_of_ae hAE,ae_restrict_mem isOpen_ball.measurableSet] with z hzLim hz
  let H:=fun r=>actualMollification F (approximateKernel r)
  have hZ1:Tendsto (fun r=>H r z*m) positiveRadiusFilter (𝓝 (F z*m)):=hzLim.mul tendsto_const_nhds
  have hZ2:=actualMollificationApproxContinuous G hG.continuous z
  have hEq:∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,H r z*m=actualMollification G (approximateKernel r) z:=by
    filter_upwards [positiveRadiusTendsto.eventually_lt_const (show 0<R/2 by positivity)] with r hr
    have hb:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (approximateKernel r):=(positiveRadiusBump r).contDiff_normed
    have hbc:HasCompactSupport (approximateKernel r):=(positiveRadiusBump r).hasCompactSupport_normed
    have hbs:tsupport (approximateKernel r)⊆closedBall 0 r.val:=by
      rw [show approximateKernel r=(positiveRadiusBump r).normed volume from rfl,(positiveRadiusBump r).tsupport_normed_eq]; rfl
    have hHr:HarmonicOnNhd (H r) (ball a (5*R/2)):=annularMollificationHarmonicOnBall Y V hweak horth
      _ hb hbc a (5*R/2) r.val hbs (fun w hw=>hA (closedBall_subset_closedBall (by linarith) hw))
    have hball:closedBall z R⊆ball a (5*R/2):=by
      intro w hw
      rw [mem_ball]
      exact (dist_triangle w z a).trans_lt (by linarith [mem_closedBall.mp hw,mem_ball.mp hz])
    have hHC:Continuous (H r):=(hbc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hF.locallyIntegrable hb).continuous
    have hrMean:=actualRadialMollifierReproduces (H r) z R hR hHC (hHr.mono hball)
    rw [←hrMean]
    change actualMollification (actualMollification F (approximateKernel r)) g z=
      actualMollification (actualMollification F g) (approximateKernel r) z
    rw [actualMollificationAssoc F _ g hF hb.continuous hbc hg.continuous hgc,
      actualMollificationAssoc F g _ hF hg.continuous hgc hb.continuous hbc,
      actualMollificationComm (approximateKernel r) g]
  have hLim:Tendsto (fun r=>H r z*m) positiveRadiusFilter (𝓝 (G z)):=hZ2.congr' (hEq.mono (fun _ hr=>hr.symm))
  have hval:F z*m=G z:=tendsto_nhds_unique hZ1 hLim
  have hFz:F z=Y z:=indicator_of_mem (hA2 hz) _
  change m⁻¹*G z=Y z
  rw [←hval,hFz]
  field_simp [ne_of_gt hm]

#print axioms annularMollificationHarmonicOnBall
#print axioms actualLocalWeyl
end
end LuRowlettLogPotential
