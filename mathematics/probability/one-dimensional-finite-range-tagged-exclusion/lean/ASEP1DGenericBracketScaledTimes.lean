import ASEP1DGenericMarkedPiecewiseRow
import ASEPGenericBlockRowGrid
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4500000
theorem genericBracket_scaledTimes {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (B:NNReal→Ω→ℝ) (c:ℝ) (hB0:∀ᵐa∂μ,B 0 a=0)
    (hLLN:Tendsto (fun T:NNReal=>∫a,|(T:ℝ)⁻¹*B T a-c|∂μ) atTop (𝓝 0))
    (R:ℕ→ℝ) (hR0:∀n,0<R n) (hRt:Tendsto R atTop atTop) (t:NNReal):
    Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c|∂μ) atTop (𝓝 0):=by
  by_cases ht:t=0
  · subst t
    have he:∀n,(∫a,|(R n)⁻¹*B ((R n).toNNReal*0) a-(0:ℝ)*c| ∂μ)=0:=by
      intro n
      rw [←integral_zero (μ:=μ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [hB0] with a ha
      simp [ha]
    change Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*0) a-(0:ℝ)*c| ∂μ) atTop (𝓝 0)
    simpa only [he] using (tendsto_const_nhds: Tendsto (fun n:ℕ=>(0:ℝ)) atTop (𝓝 0))
  have ht0:0<(t:ℝ):=by exact_mod_cast pos_iff_ne_zero.mpr ht
  have hRt2:Tendsto (fun n=>(R n*(t:ℝ)).toNNReal) atTop atTop:=by
    apply NNReal.tendsto_coe_atTop.mp
    have he:∀n,((R n*(t:ℝ)).toNNReal:ℝ)=R n*(t:ℝ):=fun n=>Real.coe_toNNReal _ (mul_nonneg (hR0 n).le ht0.le)
    simpa only [he] using hRt.atTop_mul_const ht0
  have H:=hLLN.comp hRt2
  have he:∀n,(∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c| ∂μ)=
    (t:ℝ)*(∫a,|(R n*(t:ℝ))⁻¹*B ((R n*(t:ℝ)).toNNReal) a-c| ∂μ):=by
    intro n
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    have htime:(R n*(t:ℝ)).toNNReal=(R n).toNNReal*t:=by
      rw [Real.toNNReal_mul (hR0 n).le];simp
    rw [htime]
    have H:(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c=(t:ℝ)*((R n*(t:ℝ))⁻¹*B ((R n).toNNReal*t) a-c):=by field_simp [(hR0 n).ne',ht0.ne']
    change |(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c|=(t:ℝ)*|(R n*(t:ℝ))⁻¹*B ((R n).toNNReal*t) a-c|
    rw [H,abs_mul,abs_of_nonneg (show 0≤(t:ℝ) from t.2)]
  change Tendsto (fun n=>∫a,|(R n)⁻¹*B ((R n).toNNReal*t) a-(t:ℝ)*c| ∂μ) atTop (𝓝 0)
  have he2:∀n,((R n*(t:ℝ)).toNNReal:ℝ)=R n*(t:ℝ):=fun n=>Real.coe_toNNReal _ (mul_nonneg (hR0 n).le ht0.le)
  simpa only [he,he2,Function.comp_def,mul_zero] using H.const_mul (t:ℝ)

#print axioms genericBracket_scaledTimes
end
end ASEP1D
