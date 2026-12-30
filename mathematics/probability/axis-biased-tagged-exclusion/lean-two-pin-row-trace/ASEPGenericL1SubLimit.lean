import ASEPGenericBlockRowSelectedTelescoping
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericL1SubLimit {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F G:ℕ→Ω→ℝ) (hF:∀n,Integrable (F n) μ) (hG:∀n,Integrable (G n) μ)
    (hFL:Tendsto (fun n=>∫a,|F n a| ∂μ) atTop (𝓝 0))
    (hGL:Tendsto (fun n=>∫a,|G n a| ∂μ) atTop (𝓝 0)):
    Tendsto (fun n=>∫a,|F n a-G n a| ∂μ) atTop (𝓝 0):=by
  apply squeeze_zero (fun _=>integral_nonneg fun _=>abs_nonneg _) (g:=fun n=>(∫a,|F n a| ∂μ)+(∫a,|G n a| ∂μ))
  · intro n
    rw [←integral_add (hF n).abs (hG n).abs]
    exact integral_mono ((hF n).sub (hG n)).abs ((hF n).abs.add (hG n).abs) (fun a=>abs_sub _ _)
  · simpa using hFL.add hGL

#print axioms asepGenericL1SubLimit
end
end ASEPTwoPin
