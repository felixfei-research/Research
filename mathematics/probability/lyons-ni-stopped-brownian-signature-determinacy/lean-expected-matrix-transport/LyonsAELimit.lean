import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace LyonsTransport

theorem ae_eq_of_L2_and_pointwise_sums {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℕ → Lp ℂ (2:ℝ≥0∞) μ) (l : Lp ℂ (2:ℝ≥0∞) μ)
    (F : Ω → ℂ) (hL : Tendsto s atTop (𝓝 l))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => s n ω) atTop (𝓝 (F ω))) :
    (fun ω => l ω) =ᵐ[μ] F := by
  obtain ⟨n,hn,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  filter_upwards [ha,hF] with ω hω hFω
  exact tendsto_nhds_unique hω (hFω.comp hn.tendsto_atTop)

#print axioms ae_eq_of_L2_and_pointwise_sums
end LyonsTransport
