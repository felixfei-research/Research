import LuRowlettActualChartH1Energy
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

/-- The original weak mean curvature identity and the signed (not absolute
mean curvature) exterior dual bound, together with the actually constructed
normal-multiplied test and its exact H¹ energy, supply the normalized
signed test estimate. The identity and exterior inequality are stated in
the original conformal chart, not for a normalized unknown functional. -/
theorem actualRescaledSignedDualFromOriginalChart (X N H v a:ℂ→ℝ) (r s c ω:ℝ)
    (hr:0<r) (hs:0<s) (_hω:0≤ω)
    (ha:∀ᵐ w∂annulusMeasure,a w=r^2*Real.exp (2*v (r • w))/s^2)
    (hX:∀ᵐ w∂annulusMeasure,DifferentiableAt ℝ X (r • w))
    (hN:ContinuousOn (fun w=>N (r • w)) closedAnnulus)
    (hNd:∀ w∈closedAnnulus,DifferentiableAt ℝ (fun w=>N (r • w)) w)
    (hNc:ContinuousOn (fderiv ℝ (fun w=>N (r • w))) closedAnnulus)
    (hLap:∀ T:AnnularSmoothTest,
        (∫ z in r • annulus,complexPartial X 1 z*originalChartTestX r T z)+
        (∫ z in r • annulus,complexPartial X Complex.I z*originalChartTestY r T z)=
        c*(∫ z in r • annulus,H z*N z*originalChartTest r T z*Real.exp (2*v z)))
    (hexterior:∀ S:AnnularSmoothTest,|chartSignedFunctional H v r S|≤ω*Real.sqrt (chartH1Energy v r S)):
    ∀ T:AnnularSmoothTest,|actualClassicalSignedPairing (rescaledCoordinate X r s) T|≤
      (|c| *ω)/s*Real.sqrt (weightedNormalTestMass a (fun w=>N (r • w)) (onComplex T.φ) s+
      weightedNormalTestGradient (fun w=>N (r • w)) (complexPartial (fun w=>N (r • w)) 1)
        (complexPartial (fun w=>N (r • w)) Complex.I) (onComplex T.φ) (onComplex T.dx) (onComplex T.dy)) := by
  intro T
  let S:=actualNormalProductTest (fun w=>N (r • w)) hN hNd hNc T
  have hJ:=chartNormalProductFunctional H v N r hr hN hNd hNc T
  have hE:=chartNormalProductEnergy v a r s hr hs ha (fun w=>N (r • w)) hN hNd hNc T
  have he:=hexterior S
  change |chartSignedFunctional H v r S|≤ω*Real.sqrt (chartH1Energy v r S) at he
  change chartSignedFunctional H v r S=_ at hJ
  change chartH1Energy v r S=_ at hE
  rw [hE] at he
  rw [rescaledChartDirichletPairing X r s hr hs T hX,hLap T,←hJ,abs_mul,abs_mul,abs_inv,abs_of_pos hs]
  calc
    _ ≤ s⁻¹*|c| *(ω*Real.sqrt _):=by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (mul_nonneg (inv_nonneg.2 hs.le) (abs_nonneg c))
    _ = _ :=by ring

#print axioms actualRescaledSignedDualFromOriginalChart
end
end LuRowlettLogPotential
