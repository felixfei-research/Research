import MakAllMarkedTests
import MakTraceLimit

open MeasureTheory Filter Set
open scoped Topology
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem integral_window_truncation {μ : Measure Ω} [IsFiniteMeasure μ]
    (Z : Ω→ℝ) (hZ : Integrable Z μ) (C : ℝ) (hB : ∀ᵐ ω ∂μ, |Z ω| ≤ C)
    (S : Set Ω) (hS : MeasurableSet S) :
    |(∫ ω,Z ω ∂μ)-(∫ ω,S.indicator Z ω ∂μ)| ≤ C * μ.real Sᶜ := by
  have hi : Integrable (S.indicator Z) μ := hZ.indicator hS
  have hEq : (fun ω => Z ω-S.indicator Z ω) = Sᶜ.indicator Z := by
    funext ω
    by_cases h : ω∈S <;> simp [Set.indicator,h]
  rw [← integral_sub hZ hi,hEq,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hB' : ∀ᵐ ω ∂μ, ‖Sᶜ.indicator Z ω‖ ≤ Sᶜ.indicator (fun _ => C) ω := by
    filter_upwards [hB] with ω hω
    by_cases h : ω∈S <;> simp [Set.indicator,h,Real.norm_eq_abs,hω]
  have hmono := integral_mono_ae (hZ.indicator hS.compl).norm
    ((integrable_const C).indicator hS.compl) hB'
  exact hmono.trans_eq (by rw [integral_indicator_const _ hS.compl,smul_eq_mul,mul_comm])

/-- Removal of the artificial bound on the number of observed edges. A test
depends on all marks of the actual finite variable-size window. Only the
unmarked sizes are required to be tight. -/
theorem remove_window_size_cutoff {μ : Measure Ω} [IsFiniteMeasure μ]
    (Z : ℕ→Ω→ℝ) (Z₀ : Ω→ℝ) (size : ℕ→Ω→ℕ) (size₀ : Ω→ℕ)
    (hsize : ∀ n, Measurable (size n)) (hsize₀ : Measurable size₀)
    (C : ℝ) (hB : ∀ n, ∀ᵐ ω ∂μ, |Z n ω|≤C) (hB₀ : ∀ᵐ ω ∂μ, |Z₀ ω|≤C)
    (hi : ∀ n, Integrable (Z n) μ) (hi₀ : Integrable Z₀ μ)
    (hT : ∀ M : ℕ,
      Tendsto (fun n => ∫ ω, ({z | size n z≤M} : Set Ω).indicator (Z n) ω ∂μ) atTop
        (𝓝 (∫ ω,({z | size₀ z≤M} : Set Ω).indicator Z₀ ω ∂μ)))
    (hTail : ∀ δ > (0:ℝ), ∃ M : ℕ,
      C*μ.real {ω | M < size₀ ω} ≤ δ ∧
      ∀ᶠ n in atTop, C*μ.real {ω | M < size n ω} ≤ δ) :
    Tendsto (fun n => ∫ ω,Z n ω ∂μ) atTop (𝓝 (∫ ω,Z₀ ω ∂μ)) := by
  apply tendsto_of_two_deletion_errors
    (truncated := fun M n => ∫ ω, ({z | size n z≤M} : Set Ω).indicator (Z n) ω ∂μ)
    (limTruncated := fun M => ∫ ω, ({z | size₀ z≤M} : Set Ω).indicator Z₀ ω ∂μ)
    _ _ hT
  intro δ hδ
  obtain ⟨M,h₀,hn⟩ := hTail δ hδ
  refine ⟨M,?_ ,?_⟩
  · rw [abs_sub_comm]
    exact (integral_window_truncation Z₀ hi₀ C hB₀ _ (measurableSet_le hsize₀ measurable_const)).trans
      (by simpa [compl_setOf, not_le] using h₀)
  · filter_upwards [hn] with n h
    exact (integral_window_truncation (Z n) (hi n) C (hB n) _
      (measurableSet_le (hsize n) measurable_const)).trans
      (by simpa [compl_setOf,not_le] using h)
end MakWindow
