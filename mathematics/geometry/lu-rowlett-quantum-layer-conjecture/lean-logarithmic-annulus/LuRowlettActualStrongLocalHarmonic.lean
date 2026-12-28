import LuRowlettActualWeylDerivativeRepresentation
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem actualSmoothAnnularPartialContinuous (W:ℂ→ℝ)
    (hW:ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W annulus) (e:ℂ):
    ContinuousOn (complexPartial W e) annulus:=
  (hW.continuousOn_fderiv_of_isOpen LuRowlettActual.open_annulus (by simp)).clm_apply continuousOn_const

theorem actualLocalConvolutionStrongL2 (Y:ℕ→AnnularScalarL2) (Y₀:AnnularScalarL2)
    (M:ℝ) (hM:∀ n,‖Y n‖≤M)
    (hY:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪Y n,T⟫_ℝ) atTop (𝓝 ⟪Y₀,T⟫_ℝ))
    (g:ℂ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) (c:ℝ)
    (U:Set ℂ) (hU:U⊆annulus) (hUm:MeasurableSet U)
    (u:ℕ→ℂ→ℝ) (u₀:ℂ→ℝ)
    (hu:∀ n,ContinuousOn (u n) U) (hu₀:ContinuousOn u₀ U)
    (hrep:∀ n x,x∈U→u n x=c*actualMollification (annulus.indicator (fun w=>Y n w)) g x)
    (hrep₀:∀ x,x∈U→u₀ x=c*actualMollification (annulus.indicator (fun w=>Y₀ w)) g x):
    Tendsto (fun n=>∫ x in U,‖u n x-u₀ x‖^2) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBn⟩:=actualTranslatedKernelUniformNorm g hg hgc
  have hM0:0≤M:=(norm_nonneg (Y 0)).trans (hM 0)
  have hUf:volume U≠⊤:=ne_of_lt (measure_lt_top_of_subset hU annulusFinite)
  letI:IsFiniteMeasure (volume.restrict U):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hUf.lt_top⟩
  let C:ℝ:=‖c‖*(M+‖Y₀‖)*B
  have hC:0≤C:=by unfold C;positivity
  have hbound:∀ n x,x∈U→‖u n x-u₀ x‖≤C:=by
    intro n x hx
    rw [hrep n x hx,hrep₀ x hx]
    calc
      _≤‖c*actualMollification (annulus.indicator (fun w=>Y n w)) g x‖+
        ‖c*actualMollification (annulus.indicator (fun w=>Y₀ w)) g x‖:=norm_sub_le _ _
      _≤‖c‖*(M*B)+‖c‖*(‖Y₀‖*B):=by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ((actualMollificationUniformMagnitude (Y n) g hg hgc B hBn x).trans
          (mul_le_mul_of_nonneg_right (hM n) hB)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (actualMollificationUniformMagnitude Y₀ g hg hgc B hBn x) (norm_nonneg _))
      _=C:=by unfold C;ring
  have hlim:∀ x∈U,Tendsto (fun n=>u n x) atTop (𝓝 (u₀ x)):=by
    intro x hx
    simp_rw [hrep _ x hx,hrep₀ x hx]
    exact (actualWeakConvolutionLimit Y Y₀ hY g hg hgc x).const_mul c
  have he:=tendsto_integral_of_dominated_convergence (μ:=volume.restrict U)
    (F:=fun n x=>‖u n x-u₀ x‖^2) (f:=fun _=>0) (fun _=>C^2)
    (fun n=>(((hu n).sub hu₀).norm.pow 2).aestronglyMeasurable hUm)
    (integrable_const _)
    (fun n=>(ae_restrict_mem hUm).mono fun x hx=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound n x hx) _)
    ((ae_restrict_mem hUm).mono fun x hx=>by
      have ht:=((hlim x hx).sub (tendsto_const_nhds (x:=u₀ x))).norm.pow 2
      simpa using ht)
  simpa using he

/-- Strong local L² convergence of the actual classical harmonic
representatives and their actual coordinate gradients follows from only
bounded annular L² values and weak tested convergence. The translated
radial convolution gives pointwise limits and a uniform interior majorant,
so DCT supplies the needed local compactness. -/
theorem actualHarmonicStrongLocal (Y:ℕ→AnnularScalarL2) (V:ℕ→AnnularGradientL2)
    (Y₀:AnnularScalarL2) (V₀:AnnularGradientL2)
    (M:ℝ) (hM:∀ n,‖Y n‖≤M)
    (hY:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪Y n,T⟫_ℝ) atTop (𝓝 ⟪Y₀,T⟫_ℝ))
    (hweak:∀ n (T:AnnularSmoothTest),⟪Y n,T.grad.1⟫_ℝ= -⟪(V n).1,T.value⟫_ℝ ∧
      ⟪Y n,T.grad.2⟫_ℝ= -⟪(V n).2,T.value⟫_ℝ)
    (horth:∀ n (T:AnnularSmoothTest),⟪V n,T.grad⟫_ℝ=0)
    (hweak₀:∀ T:AnnularSmoothTest,⟪Y₀,T.grad.1⟫_ℝ= -⟪V₀.1,T.value⟫_ℝ ∧
      ⟪Y₀,T.grad.2⟫_ℝ= -⟪V₀.2,T.value⟫_ℝ)
    (horth₀:∀ T:AnnularSmoothTest,⟪V₀,T.grad⟫_ℝ=0)
    (W:ℕ→ℂ→ℝ) (W₀:ℂ→ℝ)
    (hW:∀ n,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (W n) annulus)
    (hW₀:ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W₀ annulus)
    (hWE:∀ n,W n=ᶠ[ae annulusMeasure] (fun w=>Y n w))
    (hWE₀:W₀=ᶠ[ae annulusMeasure] (fun w=>Y₀ w))
    (a:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall a (8*R)⊆annulus) :
    Tendsto (fun n=>∫ x in ball a R,‖W n x-W₀ x‖^2) atTop (𝓝 0) ∧
      ∀ e:ℂ,Tendsto (fun n=>∫ x in ball a R,‖complexPartial (W n) e x-complexPartial W₀ e x‖^2) atTop (𝓝 0) := by
  let g:=radialMollifier R hR
  let c:ℝ:=(∫ w,g w)⁻¹
  have hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g:=radialMollifierSmooth R hR
  have hgc:HasCompactSupport g:=radialMollifierCompact R hR
  have hU:ball a R⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hA7:∀ x∈ball a R,closedBall x (7*R)⊆annulus:=by
    intro x hx w hw
    apply hA
    rw [mem_closedBall]
    exact (dist_triangle w x a).trans (by linarith [mem_ball.mp hx,mem_closedBall.mp hw])
  have hA6:∀ x∈ball a R,closedBall x (6*R)⊆annulus:=fun x hx=>
    (closedBall_subset_closedBall (by linarith)).trans (hA7 x hx)
  refine ⟨?_,?_⟩
  · apply actualLocalConvolutionStrongL2 Y Y₀ M hM hY g hg.continuous hgc c _ hU isOpen_ball.measurableSet W W₀
      (fun n=>(hW n).continuousOn.mono hU) (hW₀.continuousOn.mono hU)
    · intro n x hx
      exact actualWeylRadialRepresentation (Y n) (V n) (hweak n) (horth n) (W n) (hW n).continuousOn (hWE n) x R hR (hA6 x hx)
    · intro x hx
      exact actualWeylRadialRepresentation Y₀ V₀ hweak₀ horth₀ W₀ hW₀.continuousOn hWE₀ x R hR (hA6 x hx)
  · intro e
    apply actualLocalConvolutionStrongL2 Y Y₀ M hM hY (complexPartial g e) (complexPartialContDiff g e hg).continuous
      (complexPartialCompact g e hgc) c _ hU isOpen_ball.measurableSet _ _
      (fun n=>(actualSmoothAnnularPartialContinuous (W n) (hW n) e).mono hU)
      ((actualSmoothAnnularPartialContinuous W₀ hW₀ e).mono hU)
    · intro n x hx
      exact actualWeylDerivativeRepresentation (Y n) (V n) (hweak n) (horth n) (W n) (hW n).continuousOn (hWE n) x R hR (hA7 x hx) e
    · intro x hx
      exact actualWeylDerivativeRepresentation Y₀ V₀ hweak₀ horth₀ W₀ hW₀.continuousOn hWE₀ x R hR (hA7 x hx) e

#print axioms actualLocalConvolutionStrongL2
#print axioms actualHarmonicStrongLocal
end
end LuRowlettLogPotential
