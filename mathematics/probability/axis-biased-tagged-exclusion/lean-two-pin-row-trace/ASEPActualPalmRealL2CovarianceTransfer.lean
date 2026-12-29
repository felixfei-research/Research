import ASEPActualPalmHilbertCovarianceTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmRealL2InnerIntegral {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f g:Ω→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ):
    inner ℝ (hf.toLp f) (hg.toLp g)=∫a,f a*g a ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with a ha hb
  rw [ha,hb]
  simp [RCLike.inner_apply,mul_comm]

theorem actualPalmRealL2CovarianceTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (P Q X Y:NNReal→Ω→ℝ)
    (hP:∀T,MemLp (P T) 2 μ) (hQ:∀T,MemLp (Q T) 2 μ) (hX:∀T,MemLp (X T) 2 μ) (hY:∀T,MemLp (Y T) 2 μ)
    (a b c:ℝ) (ha:0≤a) (hb:0≤b)
    (hX2:∀T,(∫w,(X T w)^2 ∂μ)=(T:ℝ)*a) (hY2:∀T,(∫w,(Y T w)^2 ∂μ)=(T:ℝ)*b)
    (hXY:∀T,(∫w,X T w*Y T w ∂μ)=(T:ℝ)*c)
    (hPX:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(P T w-X T w)^2 ∂μ)) atTop (𝓝 0))
    (hQY:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,(Q T w-Y T w)^2 ∂μ)) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫w,P T w*Q T w ∂μ)) atTop (𝓝 c):=by
  let P':NNReal→Lp ℝ 2 μ:=fun T=>(hP T).toLp _
  let Q':NNReal→Lp ℝ 2 μ:=fun T=>(hQ T).toLp _
  let X':NNReal→Lp ℝ 2 μ:=fun T=>(hX T).toLp _
  let Y':NNReal→Lp ℝ 2 μ:=fun T=>(hY T).toLp _
  have hX':∀T,‖X' T‖^2=(T:ℝ)*a:=fun T=>(actualPalmRealLpSquareIntegral μ _ (hX T)).trans (hX2 T)
  have hY':∀T,‖Y' T‖^2=(T:ℝ)*b:=fun T=>(actualPalmRealLpSquareIntegral μ _ (hY T)).trans (hY2 T)
  have hXY':∀T,inner ℝ (X' T) (Y' T)=(T:ℝ)*c:=fun T=>(actualPalmRealL2InnerIntegral μ _ _ (hX T) (hY T)).trans (hXY T)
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
  apply (actualPalmHilbertCovarianceTransfer P' Q' X' Y' a b c ha hb hX' hY' hXY' hPX' hQY').congr'
  filter_upwards [] with T
  unfold P' Q'
  rw [actualPalmRealL2InnerIntegral]
#print axioms actualPalmRealL2InnerIntegral
#print axioms actualPalmRealL2CovarianceTransfer
end
end ASEPTwoPin
