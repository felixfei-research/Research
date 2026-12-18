import LyonsNormal
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LyonsTransport

def sampleSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℕ → L2 Ω μ) (ω : Ω) (z : ℂ) : ℂ :=
  ∑' n, p n ω * z^n

theorem sampleSum_analytic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℕ → L2 Ω μ) (ω : Ω) (r : ℝ≥0) (hr : 0 < r)
    (hp : Summable fun n => ‖p n ω‖*(r:ℝ)^n) :
    AnalyticOnNhd ℂ (sampleSum p ω) (EMetric.ball 0 r) := by
  let P := FormalMultilinearSeries.ofScalars ℂ (fun n => p n ω)
  have hR : (r:ℝ≥0∞) ≤ P.radius := P.le_radius_of_summable
    (by simpa [P,FormalMultilinearSeries.ofScalars_norm] using hp)
  have hP : P.sum = sampleSum p ω := by
    exact FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [← hP]
  exact (P.hasFPowerSeriesOnBall ((by exact_mod_cast hr : (0:ℝ≥0∞)<r).trans_le hR)).analyticOnNhd.mono
    (EMetric.ball_subset_ball hR)

theorem sampleSum_analytic_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : ℕ → L2 Ω μ) (r : ℝ≥0) (hr : 0 < r)
    (hp : Summable fun n => ‖p n‖*(r:ℝ)^n) :
    ∀ᵐ ω ∂μ, AnalyticOnNhd ℂ (sampleSum p ω) (EMetric.ball 0 r) :=
  (normal_disk_ae p r r.coe_nonneg hp).mono (fun ω hω => sampleSum_analytic p ω r hr hω)

theorem sampleSum_realizes_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : ℕ → L2 Ω μ) (r : ℝ≥0)
    (hp : Summable fun n => ‖p n‖*(r:ℝ)^n) (z : ℂ) (hz : ‖z‖ ≤ (r:ℝ)) :
    (fun ω => (∑' n, z^n • p n) ω) =ᵐ[μ] fun ω => sampleSum p ω z := by
  let q (n : ℕ) : L2 Ω μ := z^n • p n
  have hq : Summable fun n => ‖q n‖ := by
    refine hp.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    rw [show ‖q n‖ = ‖z‖^n*‖p n‖ by simp [q,norm_smul]]
    calc
      _ ≤ (r:ℝ)^n*‖p n‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  apply ae_eq_of_L2_and_pointwise_sums (fun n => ∑ j ∈ Finset.range n, q j)
  · exact hq.of_norm.hasSum.tendsto_sum_nat
  have hsum : ∀ᵐ ω ∂μ, ∀ n,
      (∑ j ∈ Finset.range n, q j) ω = ∑ j ∈ Finset.range n, p j ω * z^j := by
    rw [ae_all_iff]
    intro n
    have hsc : ∀ᵐ ω ∂μ, ∀ j, q j ω = z^j*p j ω := by
      rw [ae_all_iff]
      intro j
      exact Lp.coeFn_smul _ _
    induction n with
    | zero => simpa using (Lp.coeFn_zero (E:=ℂ) (p:=(2:ℝ≥0∞)) (μ:=μ))
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ j ∈ Finset.range n, q j) (q n),ih,hsc] with ω ha hi hω
      change ((∑ j ∈ Finset.range n, q j) + q n) ω = _
      rw [ha,Pi.add_apply,hi,hω n,mul_comm (z^n)]
  filter_upwards [hsum, normal_disk_ae p r r.coe_nonneg hp] with ω hω hnorm
  have hh : Summable fun n => ‖p n ω*z^n‖ := by
    refine hnorm.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  exact hh.of_norm.hasSum.tendsto_sum_nat.congr (fun n => (hω n).symm)

#print axioms sampleSum_realizes_L2
#print axioms sampleSum_analytic_ae
end LyonsTransport
