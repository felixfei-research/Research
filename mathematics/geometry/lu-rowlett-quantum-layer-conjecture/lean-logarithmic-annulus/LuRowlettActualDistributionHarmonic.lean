import LuRowlettActualCompactSmoothTest
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem scalarTestLpPairing (u:AnnularScalarL2) (g:ℂ→ℝ)
    (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc:HasCompactSupport g) (hgs:tsupport g⊆annulus) :
    ⟪u,(actualCompactSmoothTest g hg hgc hgs).value⟫_ℝ=∫ w in annulus,u w*g w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he:=((onComplexMemLp2 (actualCompactSmoothTest g hg hgc hgs).φ
    (actualCompactSmoothTest g hg hgc hgs).φL2)).coeFn_toLp
  filter_upwards [he] with w hw
  change ⟪u w,(planarScalarLp _ _) w⟫_ℝ=u w*g w
  rw [show (planarScalarLp _ _) w=onComplex (actualCompactSmoothTest g hg hgc hgs).φ w from hw]
  have hv:Complex.equivRealProdCLM.symm (w.re,w.im)=w:=Complex.equivRealProdCLM.symm_apply_apply w
  simp [actualCompactSmoothTest,onComplex,Function.comp_def,hv,RCLike.inner_apply,mul_comm]

theorem scalarTestGradPairingX (u:AnnularScalarL2) (g:ℂ→ℝ)
    (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc:HasCompactSupport g) (hgs:tsupport g⊆annulus) :
    ⟪u,(actualCompactSmoothTest g hg hgc hgs).grad.1⟫_ℝ=∫ w in annulus,u w*complexPartial g 1 w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he:=((onComplexMemLp2 (actualCompactSmoothTest g hg hgc hgs).dx
    (actualCompactSmoothTest g hg hgc hgs).dxL2)).coeFn_toLp
  filter_upwards [he] with w hw
  change ⟪u w,(planarScalarLp (actualCompactSmoothTest g hg hgc hgs).dx (actualCompactSmoothTest g hg hgc hgs).dxL2) w⟫_ℝ=u w*complexPartial g 1 w
  rw [show (planarScalarLp (actualCompactSmoothTest g hg hgc hgs).dx (actualCompactSmoothTest g hg hgc hgs).dxL2) w=onComplex (actualCompactSmoothTest g hg hgc hgs).dx w from hw]
  have hv:Complex.equivRealProdCLM.symm (w.re,w.im)=w:=Complex.equivRealProdCLM.symm_apply_apply w
  simp [actualCompactSmoothTest,onComplex,Function.comp_def,hv,RCLike.inner_apply,mul_comm]

theorem scalarTestGradPairingY (u:AnnularScalarL2) (g:ℂ→ℝ)
    (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc:HasCompactSupport g) (hgs:tsupport g⊆annulus) :
    ⟪u,(actualCompactSmoothTest g hg hgc hgs).grad.2⟫_ℝ=∫ w in annulus,u w*complexPartial g Complex.I w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have he:=((onComplexMemLp2 (actualCompactSmoothTest g hg hgc hgs).dy
    (actualCompactSmoothTest g hg hgc hgs).dyL2)).coeFn_toLp
  filter_upwards [he] with w hw
  change ⟪u w,(planarScalarLp (actualCompactSmoothTest g hg hgc hgs).dy (actualCompactSmoothTest g hg hgc hgs).dyL2) w⟫_ℝ=u w*complexPartial g Complex.I w
  rw [show (planarScalarLp (actualCompactSmoothTest g hg hgc hgs).dy (actualCompactSmoothTest g hg hgc hgs).dyL2) w=onComplex (actualCompactSmoothTest g hg hgc hgs).dy w from hw]
  have hv:Complex.equivRealProdCLM.symm (w.re,w.im)=w:=Complex.equivRealProdCLM.symm_apply_apply w
  simp [actualCompactSmoothTest,onComplex,Function.comp_def,hv,RCLike.inner_apply,mul_comm]

/-- The actual closed-gradient residual satisfies the usual distributional
Laplacian tested against all compactly supported smooth annular functions,
not just the prior encoded weak gradient-pair tests. -/
theorem actualDistributionHarmonic (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (g:ℂ→ℝ) (hg:ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc:HasCompactSupport g) (hgs:tsupport g⊆annulus) :
    ∫ w in annulus,Y w*(complexPartial (complexPartial g 1) 1 w+
      complexPartial (complexPartial g Complex.I) Complex.I w)=0 := by
  let gx:=complexPartial g 1
  let gy:=complexPartial g Complex.I
  have hgx:=complexPartialContDiff g 1 hg
  have hgy:=complexPartialContDiff g Complex.I hg
  have hxc:=complexPartialCompact g 1 hgc
  have hyc:=complexPartialCompact g Complex.I hgc
  have hxs:tsupport gx⊆annulus:=(complexPartialSupport g 1).trans hgs
  have hys:tsupport gy⊆annulus:=(complexPartialSupport g Complex.I).trans hgs
  have hx: (∫ w in annulus,Y w*complexPartial gx 1 w)= -(∫ w in annulus,V.1 w*gx w):=by
    rw [←scalarTestGradPairingX Y gx hgx hxc hxs,←scalarTestLpPairing V.1 gx hgx hxc hxs]
    exact (hweak _).1
  have hy: (∫ w in annulus,Y w*complexPartial gy Complex.I w)= -(∫ w in annulus,V.2 w*gy w):=by
    rw [←scalarTestGradPairingY Y gy hgy hyc hys,←scalarTestLpPairing V.2 gy hgy hyc hys]
    exact (hweak _).2
  have hV:=horth (actualCompactSmoothTest g hg hgc hgs)
  rw [WithLp.prod_inner_apply] at hV
  change ⟪V.1,(actualCompactSmoothTest g hg hgc hgs).grad.1⟫_ℝ+
    ⟪V.2,(actualCompactSmoothTest g hg hgc hgs).grad.2⟫_ℝ=0 at hV
  rw [scalarTestGradPairingX,scalarTestGradPairingY] at hV
  have hIX:Integrable (fun w=>Y w*complexPartial gx 1 w) annulusMeasure:=
    (Lp.memLp Y).integrable_mul (((complexPartialContDiff gx 1 hgx).continuous.memLp_of_hasCompactSupport
      (complexPartialCompact gx 1 hxc) : MemLp _ 2 volume).mono_measure Measure.restrict_le_self)
  have hIY:Integrable (fun w=>Y w*complexPartial gy Complex.I w) annulusMeasure:=
    (Lp.memLp Y).integrable_mul (((complexPartialContDiff gy Complex.I hgy).continuous.memLp_of_hasCompactSupport
      (complexPartialCompact gy Complex.I hyc) : MemLp _ 2 volume).mono_measure Measure.restrict_le_self)
  simp_rw [mul_add]
  rw [integral_add hIX hIY,hx,hy]
  change (∫ w in annulus,V.1 w*gx w)+(∫ w in annulus,V.2 w*gy w)=0 at hV
  linarith

#print axioms scalarTestLpPairing
#print axioms actualDistributionHarmonic
end
end LuRowlettLogPotential
