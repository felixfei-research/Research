import LuRowlettActualDistributionHarmonic
import Mathlib.Analysis.Convolution
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

def actualMollification (F g:ℂ→ℝ) : ℂ→ℝ :=
  F ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] g

theorem actualMollificationPartial (F g:ℂ→ℝ) (hF:LocallyIntegrable F volume)
    (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (hc:HasCompactSupport g) (e:ℂ) :
    complexPartial (actualMollification F g) e=actualMollification F (complexPartial g e) := by
  funext x
  unfold complexPartial actualMollification
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hF (hg.of_le (by simp)) x).fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hF (hc.fderiv ℝ)
    (hg.continuous_fderiv (by simp)) x e

theorem complexPartialSubLeft (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (x e:ℂ) :
    complexPartial (fun w=>g (x-w)) e=fun w=>-complexPartial g e (x-w) := by
  funext w
  unfold complexPartial
  have hd:=((hg.differentiable (by simp)).differentiableAt (x:=x-w)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_sub x)
  change (fderiv ℝ (g ∘ (fun t=>x-t)) w) e=-(fderiv ℝ g (x-w)) e
  rw [hd.fderiv]
  simp

theorem complexSecondPartialSubLeft (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (x e:ℂ) :
    complexPartial (complexPartial (fun w=>g (x-w)) e) e=
      fun w=>complexPartial (complexPartial g e) e (x-w) := by
  rw [complexPartialSubLeft g hg]
  have hn : complexPartial (fun w=>-complexPartial g e (x-w)) e =
      fun w=> -complexPartial (fun t=>complexPartial g e (x-t)) e w:=by
    funext w
    unfold complexPartial
    rw [show (fun t=>-fderiv ℝ g (x-t) e)= -(fun t=>fderiv ℝ g (x-t) e) from rfl,fderiv_neg]
    rfl
  rw [hn,complexPartialSubLeft _ (complexPartialContDiff g e hg)]
  simp

theorem actualZeroExtensionIntegrable (Y:AnnularScalarL2) :
    Integrable (annulus.indicator (fun w=>Y w)) (volume:Measure ℂ) := by
  apply (integrable_indicator_iff annulusMeasurable).mpr
  letI:IsFiniteMeasure annulusMeasure:=⟨by
    rw [show annulusMeasure=volume.restrict annulus from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact annulusFinite.lt_top⟩
  exact (Lp.memLp Y).integrable (by norm_num)

/-- Mollifying the actual weakly harmonic residual gives a genuinely classical
harmonic function at every point where its translated smooth kernel is
supported in the annulus. No Weyl regularity theorem is assumed for the
mollified function itself. -/
theorem actualHarmonicMollification (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g) (hgc:HasCompactSupport g)
    (x:ℂ) (hgs:tsupport (fun w=>g (x-w))⊆annulus) :
    ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (actualMollification (annulus.indicator (fun w=>Y w)) g) ∧
    complexPartial (complexPartial (actualMollification (annulus.indicator (fun w=>Y w)) g) 1) 1 x+
      complexPartial (complexPartial (actualMollification (annulus.indicator (fun w=>Y w)) g) Complex.I) Complex.I x=0 := by
  let F:=annulus.indicator (fun w=>Y w)
  have hF:LocallyIntegrable F volume:=(actualZeroExtensionIntegrable Y).locallyIntegrable
  refine ⟨hgc.contDiff_convolution_right _ hF hg,?_⟩
  have hshift:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (fun w=>g (x-w)):=
    hg.comp (contDiff_const.sub contDiff_id)
  have hsc:HasCompactSupport (fun w=>g (x-w)):=hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hD:=actualDistributionHarmonic Y V hweak horth _ hshift hsc hgs
  rw [complexSecondPartialSubLeft g hg,complexSecondPartialSubLeft g hg] at hD
  rw [actualMollificationPartial F g hF hg hgc,
    actualMollificationPartial F (complexPartial g 1) hF (complexPartialContDiff g 1 hg) (complexPartialCompact g 1 hgc),
    actualMollificationPartial F g hF hg hgc,
    actualMollificationPartial F (complexPartial g Complex.I) hF (complexPartialContDiff g Complex.I hg) (complexPartialCompact g Complex.I hgc)]
  unfold actualMollification
  simp only [convolution_def,ContinuousLinearMap.mul_apply']
  have hx: (∫ w, F w*complexPartial (complexPartial g 1) 1 (x-w))=
      ∫ w in annulus,Y w*complexPartial (complexPartial g 1) 1 (x-w):=by
    rw [←integral_indicator annulusMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw:w∈annulus <;> simp [F,hw]
  have hy: (∫ w, F w*complexPartial (complexPartial g Complex.I) Complex.I (x-w))=
      ∫ w in annulus,Y w*complexPartial (complexPartial g Complex.I) Complex.I (x-w):=by
    rw [←integral_indicator annulusMeasurable]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw:w∈annulus <;> simp [F,hw]
  rw [hx,hy]
  have hIX:Integrable (fun w=>Y w*complexPartial (complexPartial g 1) 1 (x-w)) annulusMeasure:=by
    apply (Lp.memLp Y).integrable_mul (q:=2)
    refine MemLp.mono_measure Measure.restrict_le_self ?_
    exact ((complexPartialContDiff _ 1 (complexPartialContDiff g 1 hg)).continuous.comp (Homeomorph.subLeft x).continuous).memLp_of_hasCompactSupport
      ((complexPartialCompact _ 1 (complexPartialCompact g 1 hgc)).comp_homeomorph (Homeomorph.subLeft x))
  have hIY:Integrable (fun w=>Y w*complexPartial (complexPartial g Complex.I) Complex.I (x-w)) annulusMeasure:=by
    apply (Lp.memLp Y).integrable_mul (q:=2)
    refine MemLp.mono_measure Measure.restrict_le_self ?_
    exact ((complexPartialContDiff _ Complex.I (complexPartialContDiff g Complex.I hg)).continuous.comp (Homeomorph.subLeft x).continuous).memLp_of_hasCompactSupport
      ((complexPartialCompact _ Complex.I (complexPartialCompact g Complex.I hgc)).comp_homeomorph (Homeomorph.subLeft x))
  simp_rw [mul_add] at hD
  rw [integral_add hIX hIY] at hD
  exact hD

#print axioms actualMollificationPartial
#print axioms actualHarmonicMollification
end
end LuRowlettLogPotential
