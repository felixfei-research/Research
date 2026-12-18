import GWClockGamma
import GWRealPowerLimit

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def annealedClockLaw {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) : Measure ℝ≥0 :=
  Measure.sum fun x : Word n=>treeSampleWeight p x • Measure.sum fun t : ℕ=>
    wordCompleteMass x ret t • clockLaw (normalizedStepScale n) t

theorem annealedClockLaw_evaluate {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) (F : ℝ≥0→ℝ≥0∞) :
    (∫⁻ x,F x ∂annealedClockLaw (n:=n) p ret) =
      ∫⁻ x : Word n,∑' t : ℕ,wordCompleteMass x ret t *
        (∫⁻ y,F y ∂clockLaw (normalizedStepScale n) t) ∂treeLaw p := by
  unfold annealedClockLaw
  rw [treeLaw_lintegral,lintegral_sum_measure]
  apply tsum_congr
  intro x
  rw [lintegral_smul_measure,lintegral_sum_measure]
  change treeSampleWeight p x * _ = treeSampleWeight p x * _
  congr 1
  apply tsum_congr
  intro t
  rw [lintegral_smul_measure]
  rfl

theorem annealedClockLaw_isProbability {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (hF : ∀ x : Word n,worstCoverMean x<⊤) :
    IsProbabilityMeasure (annealedClockLaw (n:=n) p ret) := by
  letI := treeLaw_isProbability p hp hn
  constructor
  rw [←lintegral_one,annealedClockLaw_evaluate]
  have h1 (t : ℕ) : (∫⁻ _ : ℝ≥0, 1 ∂clockLaw (normalizedStepScale n) t)=(1:ℝ≥0∞) := by
    letI := clockLaw_isProbability (normalizedStepScale n) t
    simp
  simp only [h1,mul_one,wordCompleteMass_sum _ _ (hF _),lintegral_one,measure_univ]

theorem annealed_clock_moment_le_step {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) (q : ℕ) (hq : 0<q) :
    (∫⁻ x, (x:ℝ≥0∞)^q ∂annealedClockLaw (n:=n) p ret) ≤
      ENNReal.ofReal (((q+1:ℕ):ℝ)^q) *
        ∫⁻ x, (x:ℝ≥0∞)^q ∂annealedStepLaw (n:=n) p ret := by
  rw [annealedClockLaw_evaluate,annealedStepLaw_evaluate]
  let K := ENNReal.ofReal (((q+1:ℕ):ℝ)^q)
  have hs : 0<normalizedStepScale n := zero_lt_one.trans_le (normalizedStepScale_one_le n)
  have he (t : ℕ) := clock_moment_le (normalizedStepScale n) hs t q hq
  have hEq (t : ℕ) : ((Real.toNNReal ((t:ℝ)/normalizedStepScale n):ℝ≥0∞)^q) =
      ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q) := by
    rw [ENNReal.ofReal_pow (div_nonneg (by positivity) hs.le)]
    rfl
  simp_rw [hEq]
  let F := fun x : Word n=> ∑' t : ℕ,wordCompleteMass x ret t *
    ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q)
  change _ ≤ K * ∫⁻ x,F x ∂treeLaw p
  rw [←lintegral_const_mul'' _ (measurable_of_countable _).aemeasurable]
  apply lintegral_mono
  intro x
  calc
    _ ≤ ∑' t,wordCompleteMass x ret t *
      (K * ENNReal.ofReal (((t:ℝ)/normalizedStepScale n)^q)) :=
      ENNReal.tsum_le_tsum fun t=>mul_le_mul_left' (he t) _
    _ = _ := by
      unfold F
      dsimp only
      rw [←ENNReal.tsum_mul_left]
      exact tsum_congr fun t=>by ac_rfl

#print axioms annealedClockLaw_isProbability
#print axioms annealed_clock_moment_le_step
end GWCover
