import ASEPActualPalmMarkedCompletedBracketL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmL2IndicatorDistance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (S:Set Ω) (hS:MeasurableSet S) (f g:Ω→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ):
    ‖(hf.indicator hS).toLp (S.indicator f)-(hg.indicator hS).toLp (S.indicator g)‖≤‖hf.toLp f-hg.toLp g‖:=by
  rw [←MemLp.toLp_sub,←MemLp.toLp_sub]
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae ((hf.indicator hS).sub (hg.indicator hS)).coeFn_toLp,eLpNorm_congr_ae (hf.sub hg).coeFn_toLp]
  apply ENNReal.toReal_mono (hf.sub hg).eLpNorm_ne_top
  rw [←show S.indicator (f-g) = S.indicator f-S.indicator g from Set.indicator_sub S f g]
  exact eLpNorm_indicator_le (f-g)

theorem actualPalmL2SetSquareIntegral {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (S:Set Ω) (hS:MeasurableSet S) (f:Ω→ℝ) (hf:MemLp f 2 μ):
    ‖(hf.indicator hS).toLp (S.indicator f)‖^2=∫a in S,(f a)^2 ∂μ:=by
  rw [actualPalmRealLpSquareIntegral,←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with a
  by_cases ha:a∈S <;> simp [ha]

theorem actualPalmL2SetSquareLimit {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (S:Set Ω) (hS:MeasurableSet S) (F:ℕ→Ω→ℝ) (hF:∀n,MemLp (F n) 2 μ) (G:Ω→ℝ) (hG:MemLp G 2 μ)
    (hL:Tendsto (fun n=>(hF n).toLp (F n)) atTop (𝓝 (hG.toLp G))):
    Tendsto (fun n=>∫a in S,(F n a)^2 ∂μ) atTop (𝓝 (∫a in S,(G a)^2 ∂μ)):=by
  have hI:Tendsto (fun n=>((hF n).indicator hS).toLp (S.indicator (F n))) atTop
      (𝓝 ((hG.indicator hS).toLp (S.indicator G))):=by
    rw [Metric.tendsto_nhds] at hL ⊢
    intro ε hε
    filter_upwards [hL ε hε] with n hn
    rw [dist_eq_norm] at hn ⊢
    exact (actualPalmL2IndicatorDistance μ S hS (F n) G (hF n) hG).trans_lt hn
  have H:=hI.norm.pow 2
  rw [show ‖(hG.indicator hS).toLp (S.indicator G)‖^2=∫a in S,(G a)^2 ∂μ from actualPalmL2SetSquareIntegral μ S hS G hG] at H
  exact H.congr' (Eventually.of_forall fun n=>actualPalmL2SetSquareIntegral μ S hS (F n) (hF n))

#print axioms actualPalmL2IndicatorDistance
#print axioms actualPalmL2SetSquareIntegral
#print axioms actualPalmL2SetSquareLimit
end
end ASEPTwoPin
