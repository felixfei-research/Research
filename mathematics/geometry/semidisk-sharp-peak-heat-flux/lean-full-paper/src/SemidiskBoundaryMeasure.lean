import SemidiskGreenFunctionalLimit
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace SemidiskPhysical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

def TestCC:=CompactlySupportedContinuousMap Point ℝ

theorem sourcePair_integrable {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω)
    (φ:CompactlySupportedContinuousMap Point ℝ) (n:ℕ) :
    Integrable (fun z=>φ z*sourceDensity u n z) :=
  (φ.continuous.mul (sourceDensity_continuous u n)).integrable_of_hasCompactSupport (sourceDensity_compact ho hb u n).mul_left

noncomputable def greenPositiveFunctional {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) :
    CompactlySupportedContinuousMap Point ℝ →ₚ[ℝ] ℝ where
  toFun:=sourceLimit ho hb hn hconv u hu
  map_add' φ ψ := by
    have H:sourcePair u (φ+ψ)=sourcePair u φ+sourcePair u ψ := by
      funext n
      unfold sourcePair
      change (∫ z,(φ z+ψ z)*sourceDensity u n z)=(∫ z,φ z*sourceDensity u n z)+∫ z,ψ z*sourceDensity u n z
      simp only [add_mul]
      rw [integral_add (sourcePair_integrable ho hb u φ n) (sourcePair_integrable ho hb u ψ n)]
    have h:=sourceLimit_tendsto ho hb hn hconv u hu (φ+ψ)
    change Tendsto (sourcePair u ((φ:Point→ℝ)+(ψ:Point→ℝ))) atTop _ at h
    rw [H] at h
    exact tendsto_nhds_unique h ((sourceLimit_tendsto ho hb hn hconv u hu φ).add (sourceLimit_tendsto ho hb hn hconv u hu ψ))
  map_smul' c φ := by
    have H:sourcePair u (c • φ)=c • sourcePair u φ := by
      funext n
      unfold sourcePair
      change (∫ z,(c*φ z)*sourceDensity u n z)=c*(∫ z,φ z*sourceDensity u n z)
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z;ring
    have h:=sourceLimit_tendsto ho hb hn hconv u hu (c • φ)
    change Tendsto (sourcePair u (c • (φ:Point→ℝ))) atTop _ at h
    rw [H] at h
    exact tendsto_nhds_unique h ((sourceLimit_tendsto ho hb hn hconv u hu φ).const_smul c)
  monotone' := by
    intro φ ψ h
    apply le_of_tendsto_of_tendsto' (sourceLimit_tendsto ho hb hn hconv u hu φ) (sourceLimit_tendsto ho hb hn hconv u hu ψ)
    intro n
    exact integral_mono (sourcePair_integrable ho hb u φ n) (sourcePair_integrable ho hb u ψ n)
      (fun z=>mul_le_mul_of_nonneg_right (h z) (sourceDensity_nonneg u hu n z))

noncomputable def greenBoundaryMeasure {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) : Measure Point :=
  RealRMK.rieszMeasure (greenPositiveFunctional ho hb hn hconv u hu)

theorem greenBoundaryMeasure_test {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hpc:HasCompactSupport φ) :
    (∫ z,φ z ∂greenBoundaryMeasure ho hb hn hconv u hu)=
      ∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z) := by
  let F:CompactlySupportedContinuousMap Point ℝ:=⟨⟨φ,hφ.continuous⟩,hpc⟩
  have H:=RealRMK.integral_rieszMeasure (greenPositiveFunctional ho hb hn hconv u hu) F
  change (∫ z,φ z ∂greenBoundaryMeasure ho hb hn hconv u hu)=sourceLimit ho hb hn hconv u hu F at H
  rw [H]
  exact tendsto_nhds_unique (sourceLimit_tendsto ho hb hn hconv u hu F) (sourceDensity_test_limit ho hb u φ hφ hpc)

#print axioms greenBoundaryMeasure_test
end SemidiskPhysical
