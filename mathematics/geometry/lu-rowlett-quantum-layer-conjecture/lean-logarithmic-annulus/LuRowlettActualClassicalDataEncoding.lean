import LuRowlettActualClassicalAnnularContradiction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def actualClassicalCentered (F:ℂ→ℝ) (hF:ContinuousOn F closedAnnulus):AnnularScalarL2:=
  (continuousAnnularMemLp _ (hF.sub (continuousOn_const (c:=annularMean F)))).toLp (fun w=>F w-annularMean F)

def actualClassicalGradient (F:ℂ→ℝ) (hFc:ContinuousOn (fderiv ℝ F) closedAnnulus):AnnularGradientL2:=
  WithLp.toLp 2 ((continuousAnnularMemLp _ (hFc.clm_apply (continuousOn_const (c:=(1:ℂ))))).toLp (complexPartial F 1),
    (continuousAnnularMemLp _ (hFc.clm_apply (continuousOn_const (c:=Complex.I)))).toLp (complexPartial F Complex.I))

def actualClassicalGradientVector (F:Fin 3→ℂ→ℝ) (e:ℂ) (w:ℂ):Vector3:=
  WithLp.toLp 2 (fun i=>complexPartial (F i) e w)

theorem actualClassicalGradientAE (F:Fin 3→ℂ→ℝ)
    (hFc:∀ i,ContinuousOn (fderiv ℝ (F i)) closedAnnulus):
    (∀ᵐ w∂annulusMeasure,actualGradientVectorX (fun i=>actualClassicalGradient (F i) (hFc i)) w=
      actualClassicalGradientVector F 1 w) ∧
    (∀ᵐ w∂annulusMeasure,actualGradientVectorY (fun i=>actualClassicalGradient (F i) (hFc i)) w=
      actualClassicalGradientVector F Complex.I w) := by
  have hx:∀ i:Fin 3,∀ᵐ w∂annulusMeasure,(actualClassicalGradient (F i) (hFc i)).1 w=complexPartial (F i) 1 w:=by
    intro i
    exact MemLp.coeFn_toLp (continuousAnnularMemLp _ ((hFc i).clm_apply (continuousOn_const (c:=(1:ℂ)))))
  have hy:∀ i:Fin 3,∀ᵐ w∂annulusMeasure,(actualClassicalGradient (F i) (hFc i)).2 w=complexPartial (F i) Complex.I w:=by
    intro i
    exact MemLp.coeFn_toLp (continuousAnnularMemLp _ ((hFc i).clm_apply (continuousOn_const (c:=Complex.I))))
  constructor
  · filter_upwards [ae_all_iff.mpr hx] with w hw
    unfold actualGradientVectorX actualClassicalGradientVector
    congr 1
    funext i
    exact hw i
  · filter_upwards [ae_all_iff.mpr hy] with w hw
    unfold actualGradientVectorY actualClassicalGradientVector
    congr 1
    funext i
    exact hw i

theorem actualClassicalGradientPairing (F:ℂ→ℝ)
    (hFc:ContinuousOn (fderiv ℝ F) closedAnnulus)
    (T:AnnularSmoothTest):
    ⟪actualClassicalGradient F hFc,T.grad⟫_ℝ=
      (∫ w in annulus,complexPartial F 1 w*onComplex T.dx w)+
      (∫ w in annulus,complexPartial F Complex.I w*onComplex T.dy w) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(actualClassicalGradient F hFc).1,planarScalarLp T.dx T.dxL2⟫_ℝ+
    ⟪(actualClassicalGradient F hFc).2,planarScalarLp T.dy T.dyL2⟫_ℝ=_
  rw [actualEncodedTestPairing,actualEncodedTestPairing]
  congr 1
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ w∂annulusMeasure,(actualClassicalGradient F hFc).1 w=complexPartial F 1 w from MemLp.coeFn_toLp (continuousAnnularMemLp _ (hFc.clm_apply (continuousOn_const (c:=(1:ℂ)))))] with w hw
    rw [hw]
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ w∂annulusMeasure,(actualClassicalGradient F hFc).2 w=complexPartial F Complex.I w from MemLp.coeFn_toLp (continuousAnnularMemLp _ (hFc.clm_apply (continuousOn_const (c:=Complex.I))))] with w hw
    rw [hw]

#print axioms actualClassicalGradientAE
#print axioms actualClassicalGradientPairing
end
end LuRowlettLogPotential
