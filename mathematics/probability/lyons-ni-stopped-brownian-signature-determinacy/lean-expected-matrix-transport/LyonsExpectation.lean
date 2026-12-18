import LyonsAnalytic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace LyonsTransport
theorem integral_lp_eq_inner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (v : L2 Ω μ) :
    (∫ ω, v ω ∂μ) = ⟪Lp.const 2 μ (1:ℂ), v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p:=2) (μ:=μ) (c:=(1:ℂ))] with ω hω
  simp [hω, RCLike.inner_apply]

/-- No square-integrability, moment bound or analytic radius for the second development. -/
theorem transform_expectations {Ω Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (i : E →ₗᵢ[ℂ] L2 Ω μ) (j : E →ₗᵢ[ℂ] L2 Θ ν)
    (one : E) (hi : i one = Lp.const 2 μ (1:ℂ)) (hj : j one = Lp.const 2 ν (1:ℂ))
    (D : Set ℂ) (ho : IsOpen D) (hc : IsPreconnected D)
    (F : ℂ → E) (hF : AnalyticOnNhd ℂ F D)
    (f : Ω → ℂ → ℂ) (g : Θ → ℂ → ℂ)
    (hf : ∀ x ∈ D, (fun ω => i (F x) ω) =ᵐ[μ] fun ω => f ω x)
    (hg : ∀ᵐ ω ∂ν, AnalyticOnNhd ℂ (g ω) D)
    (r : ℝ≥0) (hr : 0 < r) (h0 : (0:ℂ) ∈ D)
    (p : ℕ → E) (hp : Summable fun n => ‖p n‖*(r:ℝ)^n)
    (hseed : ∀ x ∈ Metric.ball 0 (r:ℝ), HasSum (fun n => x^n • p n) (F x))
    (hTaylor : ∀ᵐ ω ∂ν, ∀ x ∈ Metric.ball 0 (r:ℝ),
      g ω x = ∑' n, j (p n) ω*x^n) :
    ∀ x ∈ D, (∫ ω, f ω x ∂μ) = ∫ ω, g ω x ∂ν := by
  let V := Metric.ball (0:ℂ) (r:ℝ)
  have h0V : (0:ℂ) ∈ V := Metric.mem_ball_self (by exact_mod_cast hr)
  have hJ : AnalyticOnNhd ℂ (fun x => j (F x)) D := by
    intro x hx
    exact (j.toContinuousLinearMap.analyticAt (F x)).comp (hF x hx)
  have hrep := analytic_transport D ho hc _ hJ g hg V Metric.isOpen_ball ⟨0,h0,h0V⟩ ?_
  · intro x hx
    rw [← integral_congr_ae (hf x hx), ← integral_congr_ae (hrep x hx),
      integral_lp_eq_inner, integral_lp_eq_inner, ← hi, ← hj, i.inner_map_map, j.inner_map_map]
  · intro x hx
    have hm := (j.toContinuousLinearMap.hasSum (hseed x hx)).tsum_eq
    change (∑' n, j (x^n • p n)) = j (F x) at hm
    simp only [map_smul] at hm
    rw [← hm]
    have hp' : Summable fun n => ‖j (p n)‖ * (r:ℝ)^n := by simpa using hp
    have hx' : ‖x‖ ≤ (r:ℝ) := (by simpa [V,Metric.mem_ball] using hx : ‖x‖ < (r:ℝ)).le
    exact (sampleSum_realizes_L2 (fun n => j (p n)) r hp' x hx').trans
      (hTaylor.mono fun ω hh => (hh x hx).symm)

#print axioms transform_expectations
