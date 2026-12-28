import LuRowlettActualConformalChartRescaling
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem chartAnnulusIntegral (r:ℝ) (hr:0<r) (G:ℂ→ℝ):
    (∫ z in r • annulus,G z)=r^2*(∫ w in annulus,G (r • w)) := by
  have he:=Measure.setIntegral_comp_smul_of_pos (volume:Measure ℂ) G annulus hr
  rw [Complex.finrank_real_complex,smul_eq_mul] at he
  rw [he]
  field_simp

theorem chartAnnulusInvScale (r:ℝ) (hr:0<r) (w:ℂ):r⁻¹ • (r • w)=w:=by
  rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

def originalChartTest (r:ℝ) (T:AnnularSmoothTest) (z:ℂ):ℝ:=onComplex T.φ (r⁻¹ • z)
def originalChartTestX (r:ℝ) (T:AnnularSmoothTest) (z:ℂ):ℝ:=r⁻¹*onComplex T.dx (r⁻¹ • z)
def originalChartTestY (r:ℝ) (T:AnnularSmoothTest) (z:ℂ):ℝ:=r⁻¹*onComplex T.dy (r⁻¹ • z)

theorem originalChartTestScaling (r:ℝ) (hr:0<r) (T:AnnularSmoothTest) (w:ℂ):
    originalChartTest r T (r • w)=onComplex T.φ w ∧
    originalChartTestX r T (r • w)=r⁻¹*onComplex T.dx w ∧
    originalChartTestY r T (r • w)=r⁻¹*onComplex T.dy w:=by
  unfold originalChartTest originalChartTestX originalChartTestY
  rw [chartAnnulusInvScale r hr]
  exact ⟨rfl,rfl,rfl⟩

/-- Actual Dirichlet pairing under the conformal chart dilation; no
Jacobian or rescaling of the test functional assumed. -/
theorem rescaledChartDirichletPairing (X:ℂ→ℝ) (r s:ℝ) (hr:0<r) (hs:0<s) (T:AnnularSmoothTest)
    (hX:∀ᵐ w∂annulusMeasure,DifferentiableAt ℝ X (r • w)):
    actualClassicalSignedPairing (rescaledCoordinate X r s) T =
      s⁻¹*((∫ z in r • annulus,complexPartial X 1 z*originalChartTestX r T z)+
      (∫ z in r • annulus,complexPartial X Complex.I z*originalChartTestY r T z)) := by
  unfold actualClassicalSignedPairing
  have hx:(∫ w in annulus,complexPartial (rescaledCoordinate X r s) 1 w*onComplex T.dx w)=
      (r/s)*(∫ w in annulus,complexPartial X 1 (r • w)*onComplex T.dx w):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hX] with w hw
    rw [rescaledCoordinatePartial X r s 1 w hw]
    ring
  have hy:(∫ w in annulus,complexPartial (rescaledCoordinate X r s) Complex.I w*onComplex T.dy w)=
      (r/s)*(∫ w in annulus,complexPartial X Complex.I (r • w)*onComplex T.dy w):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hX] with w hw
    rw [rescaledCoordinatePartial X r s Complex.I w hw]
    ring
  have hpx:(∫ z in r • annulus,complexPartial X 1 z*originalChartTestX r T z)=
      r^2*r⁻¹*(∫ w in annulus,complexPartial X 1 (r • w)*onComplex T.dx w):=by
    rw [chartAnnulusIntegral r hr, mul_assoc]
    apply congrArg (fun x:ℝ=>r^2*x)
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [(originalChartTestScaling r hr T w).2.1]
    ring
  have hpy:(∫ z in r • annulus,complexPartial X Complex.I z*originalChartTestY r T z)=
      r^2*r⁻¹*(∫ w in annulus,complexPartial X Complex.I (r • w)*onComplex T.dy w):=by
    rw [chartAnnulusIntegral r hr,mul_assoc]
    apply congrArg (fun x:ℝ=>r^2*x)
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [(originalChartTestScaling r hr T w).2.2]
    ring
  rw [hx,hy,hpx,hpy]
  field_simp

#print axioms chartAnnulusIntegral
#print axioms rescaledChartDirichletPairing
end
end LuRowlettLogPotential
