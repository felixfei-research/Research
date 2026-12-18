import GWWeakMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology
noncomputable section
namespace GWCover

theorem real_power_moments_of_distribution (μ : ℕ→ProbabilityMeasure ℝ≥0)
    (ν : ProbabilityMeasure ℝ≥0) (hμ : Tendsto μ atTop (𝓝 ν))
    (p : ℝ) (hp : 1≤p) (q : ℕ) (hq : 2*p≤q)
    (C : ℝ≥0∞) (hC : C<⊤)
    (hMom : ∀ n,(∫⁻ x, (x:ℝ≥0∞)^q ∂(μ n:Measure ℝ≥0))≤C) :
    (∫⁻ x,(x:ℝ≥0∞)^p ∂(ν:Measure ℝ≥0))<⊤ ∧
    Tendsto (fun n=>(∫⁻ x,(x:ℝ≥0∞)^p ∂(μ n:Measure ℝ≥0)).toReal)
      atTop (𝓝 ((∫⁻ x,(x:ℝ≥0∞)^p ∂(ν:Measure ℝ≥0)).toReal)) := by
  have hp0 : 0≤p := by linarith
  have hpt (x : ℝ≥0) : ((x^p:ℝ≥0):ℝ≥0∞)^2≤1+(x:ℝ≥0∞)^q := by
    rw [←ENNReal.coe_pow,←NNReal.rpow_mul_natCast, Nat.cast_ofNat,show p*(2:ℝ)=2*p by ring]
    by_cases hx : x≤1
    · exact ((ENNReal.coe_le_coe.mpr (NNReal.rpow_le_one hx (show 0≤2*p by positivity))).trans le_self_add)
    · have hL := NNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hq
      rw [NNReal.rpow_natCast] at hL
      exact ((by exact_mod_cast hL : ((x^(2*p):ℝ≥0):ℝ≥0∞)≤(x:ℝ≥0∞)^q)).trans le_add_self
  have H (n) : (∫⁻ x : ℝ≥0, ((x^p:ℝ≥0):ℝ≥0∞)^2 ∂(μ n:Measure ℝ≥0))≤1+C := by
    apply (lintegral_mono hpt).trans
    rw [lintegral_add_left measurable_const,lintegral_one,measure_univ]
    exact add_le_add_left (hMom n) _
  have he := weak_nonneg_second_moment μ ν hμ (fun x : ℝ≥0=>x^p)
    (NNReal.continuous_rpow_const hp0) (1+C) (ENNReal.add_lt_top.mpr ⟨by norm_num,hC⟩) H
  simpa only [ENNReal.coe_rpow_of_nonneg _ hp0] using he

#print axioms real_power_moments_of_distribution
end GWCover
