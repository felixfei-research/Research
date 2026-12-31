import VBCriticalNorm
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section
namespace VirasoroFull
open VirasoroCollapse

theorem vb_peak_norm_limit : Tendsto (fun N : ℕ => normSq (1/2) (fun x=>(vbPeak (N+1) x:ℂ))) atTop (𝓝 0) := by
  have hh : Tendsto (fun N : ℕ => (vbHarmonic (N+1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (vb_harmonic_inf.comp (tendsto_add_atTop_nat 1))
  have hu : Tendsto (fun N : ℕ => 4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (hh.pow 2)).add (tendsto_const_nhds.mul hh) : Tendsto _ _ _)
  have hue : Tendsto (fun N : ℕ => ENNReal.ofReal (4*(vbHarmonic (N+1))⁻¹^2+4*(vbHarmonic (N+1))⁻¹)) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hue (fun i=>bot_le) vb_critical_norm_bound

#print axioms vb_peak_norm_limit
end VirasoroFull
