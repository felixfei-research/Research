import RobinStripLimitExtract
import RobinDivergentSequenceStart
import RobinPlanarScaleNormalize
import RobinMovingDirichletConvergence
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2200000
theorem aligned_gap_zero_impossible (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0≤β n)
    (hGap:Tendsto (fun n=>alignedPhysicalGap (K n) (β n)) atTop (𝓝 0)):False := by
  obtain ⟨s⟩:=divergent_sequence_of_gap_zero K β hβ hGap
  obtain ⟨d⟩:=DivergentEigenSequence.exists_of_sequence s
  obtain ⟨S⟩:=DivergentSpectralLimits.exists_of_eigen d
  obtain ⟨T⟩:=StripSpectralGeometry.exists_of_spectral S
  obtain ⟨Q⟩:=strip_limit_extract T
  exact strip_limit_impossible Q
theorem aligned_uniform_gap : ∃ c:ℝ,0<c ∧ ∀ K:DiameterAlignedBody,∀ β≥0,c≤alignedPhysicalGap K β := by
  by_contra! H
  have h (n:ℕ):∃ K:DiameterAlignedBody,∃ β:ℝ,0≤β ∧ alignedPhysicalGap K β<1/((n:ℝ)+1):=H _ (by positivity)
  choose K β hβ hG using h
  have hL (n:ℕ):0≤alignedPhysicalGap (K n) (β n):=(robin_planar_strict_actual_gap (alignedRobinCentered (K n)) (hβ n)).le
  have hT:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
      apply Filter.tendsto_atTop.mpr
      intro b
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with n hn
      linarith
    simpa [one_div] using (tendsto_inv_atTop_zero.comp H)
  exact aligned_gap_zero_impossible K β hβ (squeeze_zero hL (fun n=>(hG n).le) hT)
theorem planar_uniform_gap_finite : ∃ c:ℝ,0<c ∧ ∀ K:CenteredRegion 2,∀ β≥0,c/(Metric.diam K.region.carrier)^2≤robinEigenvalue K β 1-robinEigenvalue K β 0:=by
  obtain ⟨c,hc,h⟩:=aligned_uniform_gap
  exact ⟨c,hc,robin_planar_full_of_aligned c hc h⟩
#print axioms aligned_gap_zero_impossible
#print axioms aligned_uniform_gap
#print axioms planar_uniform_gap_finite
end RobinFull
