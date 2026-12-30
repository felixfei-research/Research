import ASEPActualPalmRealL2CovarianceTransfer
import ASEP1DGenericAsymptoticHilbertCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000

theorem genericAsymptoticRealL2CovarianceTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (P Q X Y:NNReal→Ω→ℝ)
    (hP:∀T,MemLp (P T) 2 μ) (hQ:∀T,MemLp (Q T) 2 μ) (hX:∀T,MemLp (X T) 2 μ) (hY:∀T,MemLp (Y T) 2 μ)
    (a b c:ℝ) (ha:0≤a) (hb:0≤b)
    (hX2:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(X T w)^2 ∂μ)) atTop (𝓝 a)) (hY2:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(Y T w)^2 ∂μ)) atTop (𝓝 b))
    (hXY:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,X T w*Y T w ∂μ)) atTop (𝓝 c))
    (hPX:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(P T w-X T w)^2 ∂μ)) atTop (𝓝 0))
    (hQY:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(Q T w-Y T w)^2 ∂μ)) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,P T w*Q T w ∂μ)) atTop (𝓝 c):=by
  let P':NNReal→Lp ℝ 2 μ:=fun T=>(hP T).toLp _
  let Q':NNReal→Lp ℝ 2 μ:=fun T=>(hQ T).toLp _
  let X':NNReal→Lp ℝ 2 μ:=fun T=>(hX T).toLp _
  let Y':NNReal→Lp ℝ 2 μ:=fun T=>(hY T).toLp _
  have hX':Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖X' T‖^2) atTop (𝓝 a):=by
    apply hX2.congr
    intro T
    unfold X';rw [actualPalmRealLpSquareIntegral]
  have hY':Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖Y' T‖^2) atTop (𝓝 b):=by
    apply hY2.congr
    intro T
    unfold Y';rw [actualPalmRealLpSquareIntegral]
  have hXY':Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*inner ℝ (X' T) (Y' T)) atTop (𝓝 c):=by
    apply hXY.congr
    intro T
    unfold X' Y';rw [actualPalmRealL2InnerIntegral]
  have hPX':Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖P' T-X' T‖^2) atTop (𝓝 0):=by
    apply hPX.congr'
    filter_upwards [] with T
    unfold P' X'
    rw [←MemLp.toLp_sub (hP T) (hX T),actualPalmRealLpSquareIntegral]
    rfl
  have hQY':Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*‖Q' T-Y' T‖^2) atTop (𝓝 0):=by
    apply hQY.congr'
    filter_upwards [] with T
    unfold Q' Y'
    rw [←MemLp.toLp_sub (hQ T) (hY T),actualPalmRealLpSquareIntegral]
    rfl
  apply (genericAsymptoticHilbertCovarianceTransfer P' Q' X' Y' a b c ha hb hX' hY' hXY' hPX' hQY').congr'
  filter_upwards [] with T
  unfold P' Q'
  rw [actualPalmRealL2InnerIntegral]
#print axioms genericAsymptoticRealL2CovarianceTransfer
end
end ASEP1D
