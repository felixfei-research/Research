import LuRowlettActualNormalProductTest
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

def chartH1Energy (v:ℂ→ℝ) (r:ℝ) (T:AnnularSmoothTest):ℝ:=
  (∫ z in r • annulus,Real.exp (2*v z)*(originalChartTest r T z)^2)+
  (∫ z in r • annulus,(originalChartTestX r T z)^2+(originalChartTestY r T z)^2)

def chartSignedFunctional (H v:ℂ→ℝ) (r:ℝ) (T:AnnularSmoothTest):ℝ:=
  ∫ z in r • annulus,H z*originalChartTest r T z*Real.exp (2*v z)

/-- Original conformal area and Dirichlet energy of the actual transported
test. This equality is the coordinate change, not an assumed energy bound. -/
theorem chartH1EnergyRescaling (v a:ℂ→ℝ) (r s:ℝ) (hr:0<r) (hs:0<s)
    (ha:∀ᵐ w∂annulusMeasure,a w=r^2*Real.exp (2*v (r • w))/s^2)
    (T:AnnularSmoothTest):
    chartH1Energy v r T=
      s^2*(∫ w in annulus,a w*(onComplex T.φ w)^2)+
      (∫ w in annulus,(onComplex T.dx w)^2+(onComplex T.dy w)^2) := by
  unfold chartH1Energy
  congr 1
  · rw [chartAnnulusIntegral r hr,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha] with w hw
    rw [(originalChartTestScaling r hr T w).1,hw]
    field_simp
  · rw [chartAnnulusIntegral r hr,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [(originalChartTestScaling r hr T w).2.1,(originalChartTestScaling r hr T w).2.2]
    field_simp

theorem chartNormalProductEnergy (v a:ℂ→ℝ) (r s:ℝ) (hr:0<r) (hs:0<s)
    (ha:∀ᵐ w∂annulusMeasure,a w=r^2*Real.exp (2*v (r • w))/s^2)
    (N:ℂ→ℝ) (hN:ContinuousOn N closedAnnulus)
    (hNd:∀ w∈closedAnnulus,DifferentiableAt ℝ N w)
    (hNc:ContinuousOn (fderiv ℝ N) closedAnnulus)
    (T:AnnularSmoothTest):
    chartH1Energy v r (actualNormalProductTest N hN hNd hNc T)=
      weightedNormalTestMass a N (onComplex T.φ) s+
      weightedNormalTestGradient N (complexPartial N 1) (complexPartial N Complex.I) (onComplex T.φ) (onComplex T.dx) (onComplex T.dy) := by
  rw [chartH1EnergyRescaling v a r s hr hs ha]
  unfold weightedNormalTestMass weightedNormalTestGradient
  congr 1

theorem chartNormalProductFunctional (H v N:ℂ→ℝ) (r:ℝ) (hr:0<r)
    (hN:ContinuousOn (fun w=>N (r • w)) closedAnnulus)
    (hNd:∀ w∈closedAnnulus,DifferentiableAt ℝ (fun w=>N (r • w)) w)
    (hNc:ContinuousOn (fderiv ℝ (fun w=>N (r • w))) closedAnnulus)
    (T:AnnularSmoothTest):
    chartSignedFunctional H v r (actualNormalProductTest (fun w=>N (r • w)) hN hNd hNc T)=
       ∫ z in r • annulus,H z*N z*originalChartTest r T z*Real.exp (2*v z) := by
  unfold chartSignedFunctional
  apply integral_congr_ae
  filter_upwards with z
  unfold originalChartTest
  rw [(normalProductTestComponents (fun w=>N (r • w)) hN hNd hNc T (r⁻¹ • z)).1,
    smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  ring

#print axioms chartH1EnergyRescaling
#print axioms chartNormalProductEnergy
#print axioms chartNormalProductFunctional
end
end LuRowlettLogPotential
