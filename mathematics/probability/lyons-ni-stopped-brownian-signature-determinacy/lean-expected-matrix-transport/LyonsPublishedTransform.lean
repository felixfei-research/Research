import LyonsMain
import LyonsProjective
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix.Norms.Operator
noncomputable section
namespace LyonsTransport

/-- Entire projective tensor space, quantified only at the positive integer radii
in the paper. This is a pointwise property of a signature, not a moment assumption. -/
def entireProjective {d : ℕ} (q : List (Fin d) → ℝ) : Prop :=
  ∀ R : ℕ, 0 < R →
    Summable fun n => projLevel (fun w : Fin n → Fin d => q (List.ofFn w)) * (R:ℝ)^n

theorem entireProjective_iff {d : ℕ} (q : List (Fin d) → ℝ) :
    entireProjective q ↔ entireWords q := by
  rw [entireWords_iff_projective]
  constructor
  · intro h R hR
    obtain ⟨m,hm⟩ := exists_nat_gt R
    have hm' : 0 < m := by exact_mod_cast (hR.trans_lt hm)
    exact (h m hm').of_nonneg_of_le
      (fun n => mul_nonneg (projective_coord_comparison _).1 (pow_nonneg hR n))
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hm.le _)
        (projective_coord_comparison _).1)
  · exact fun h R _ => h R (Nat.cast_nonneg R)

/-- All finite matrix developments have the same expectation, on the analytic
domain of the reference law. Actual reference L² analyticity is supplied; the
competitor only shares the paper's entire group-like space and word expectations. -/
theorem published_arbitrary_competitor_transform {Ω Θ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] {μ : Measure Ω} {ν : Measure Θ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d k : ℕ} (B : Fin d → Mat k)
    (q : Ω → List (Fin d) → ℝ) (t : Θ → List (Fin d) → ℝ)
    (hq : ∀ w, Integrable (fun ω => q ω w) μ)
    (ht : ∀ w, Integrable (fun ω => t ω w) ν)
    (hqs : ∀ᵐ ω ∂μ, SignatureShuffle.GroupLike (q ω))
    (hts : ∀ᵐ ω ∂ν, SignatureShuffle.GroupLike (t ω))
    (hqe : ∀ᵐ ω ∂μ, entireProjective (q ω))
    (hte : ∀ᵐ ω ∂ν, entireProjective (t ω))
    (hm : ∀ w, (∫ ω, q ω w ∂μ) = ∫ ω, t ω w ∂ν)
    (D : Set ℂ) (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℂ) ∈ D)
    (F : Fin (k+1) → Fin (k+1) → ℂ → L2 Ω μ) (hF : ∀ a b, AnalyticOnNhd ℂ (F a b) D)
    (hrep : ∀ a b z, z ∈ D → (fun ω => F a b z ω) =ᵐ[μ]
      fun ω => matrixDev B a b (q ω) z) :
    ∀ z ∈ D, (Matrix.of fun a b => ∫ ω, matrixDev B a b (q ω) z ∂μ) =
      (Matrix.of fun a b => ∫ ω, matrixDev B a b (t ω) z ∂ν) := by
  intro z hz
  ext a b
  exact arbitrary_competitor_matrix_transform B a b q t hq ht hqs hts
    (hqe.mono fun ω h => (entireProjective_iff (q ω)).mp h)
    (hte.mono fun ω h => (entireProjective_iff (t ω)).mp h)
    hm D ho hc h0 (F a b) (hF a b) (hrep a b) _ hz

#print axioms published_arbitrary_competitor_transform
