import LyonsAELimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace LyonsTransport

abbrev L2 (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℂ (2:ℝ≥0∞) μ

theorem abs_sum_ae_of_L2_abs_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : ℕ → L2 Ω μ) (hp : Summable fun n => ‖p n‖) :
    ∀ᵐ ω ∂μ, Summable fun n => ‖p n ω‖ := by
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖p n ω‖ₑ) μ :=
    (Lp.aestronglyMeasurable (p n)).enorm
  have hp' : (∑' n, ‖p n‖ₑ) ≠ ∞ := by
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f:=fun n => ‖p n‖₊)).2 hp
  have hf' : (∑' n, ∫⁻ ω, ‖p n ω‖ₑ ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hp'
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← eLpNorm_one_eq_lintegral_enorm, Lp.enorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.aestronglyMeasurable _)
  rw [← lintegral_tsum hm] at hf'
  refine (ae_lt_top' (AEMeasurable.ennreal_tsum hm) hf').mono ?_
  intro x hx
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f:=fun n => ‖p n x‖₊)).1 hx.ne

theorem normal_disk_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : ℕ → L2 Ω μ) (r : ℝ) (hr : 0 ≤ r)
    (hp : Summable fun n => ‖p n‖*r^n) :
    ∀ᵐ ω ∂μ, Summable fun n => ‖p n ω‖*r^n := by
  let q (n : ℕ) := ((r:ℂ)^n) • p n
  have hq : Summable fun n => ‖q n‖ := by
    simpa [q,norm_smul,norm_pow,Complex.norm_real,abs_of_nonneg hr,mul_comm] using hp
  have he : ∀ᵐ ω ∂μ, ∀ n, q n ω = (r:ℂ)^n * p n ω := by
    rw [ae_all_iff]
    intro n
    exact Lp.coeFn_smul _ _
  filter_upwards [abs_sum_ae_of_L2_abs_sum q hq,he] with ω hw h
  apply hw.congr
  intro n
  rw [h,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_comm]

#print axioms normal_disk_ae
end LyonsTransport
