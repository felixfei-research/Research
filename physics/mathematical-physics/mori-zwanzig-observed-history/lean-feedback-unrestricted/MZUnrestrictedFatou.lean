/- Generalization of published finite-feedback module MZFeedbackFatouDraft.lean; see source receipts. -/
import MZUnrestrictedAverageL2

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZFeedbackUnrestricted

theorem feedback_integral_le_limit_of_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : ℕ → α → ℝ) (Y : α → ℝ) (b : ℕ → ℝ) (B : ℝ)
    (hX : ∀ n, Integrable (X n) μ) (hY : Integrable Y μ)
    (hx : ∀ n x, 0≤X n x) (hy : ∀ x, 0≤Y x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (Y x)))
    (hb : Tendsto b atTop (𝓝 B))
    (hle : ∀ n, (∫ x, X n x ∂μ)≤b n) : (∫ x, Y x ∂μ)≤B := by
  have hB : 0≤B := ge_of_tendsto' hb (fun n => (integral_nonneg (hx n)).trans (hle n))
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hY (Filter.Eventually.of_forall hy)]
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (X n x)) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ht] with x h
      exact (ENNReal.tendsto_ofReal h).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (X n x) ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hX n).aemeasurable.ennreal_ofReal)
    _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop := by
      apply Filter.liminf_le_liminf
      · filter_upwards [] with n
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hX n) (Filter.Eventually.of_forall (hx n))]
        exact ENNReal.ofReal_le_ofReal (hle n)
      · exact ⟨0,Filter.Eventually.of_forall (fun x => zero_le _)⟩
      · exact isCoboundedUnder_ge_of_le atTop (fun _ => le_top)
    _ = ENNReal.ofReal B := (ENNReal.tendsto_ofReal hb).liminf_eq

#print axioms feedback_integral_le_limit_of_nonneg
end MZFeedbackUnrestricted
