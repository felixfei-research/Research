import AABPoissonSortedMarks
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal
noncomputable section
namespace AABFluid
open Classical

theorem poissonPMF_factorial_cancel (r : ℝ≥0) (k : ℕ) :
    poissonPMF r k * (k.factorial : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-(r:ℝ)) * (r:ℝ)^k) := by
  change ENNReal.ofReal (poissonPMFReal r k) * (k.factorial : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul poissonPMFReal_nonneg]
  congr 1
  unfold poissonPMFReal
  exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.factorial_ne_zero k))

/-- Expectation of a point-configuration observable in the actual finite marked
Poisson law. The Poisson factorial is canceled by the exact ordering of entire
time–mark pairs; the zero-point fiber is included. -/
theorem poisson_rectangle_ordered_uncancelled {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] {c : X → ℝ}
    (hc : Measurable c) [NoAtoms (μ.map c)]
    (F : PoissonRectangleSample X → ℝ≥0∞) (hm : Measurable F)
    (hs : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (z : Fin k→X), F ⟨k,z ∘ σ⟩ = F ⟨k,z⟩) :
    (∫⁻ z,F z ∂poissonRectangleLaw r μ) =
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^k) *
      ∫⁻ z in {z : Fin k→X | StrictMono (c ∘ z)}, F ⟨k,z⟩
        ∂Measure.pi (fun _ : Fin k => μ) := by
  rw [poissonRectangleLaw, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [lintegral_smul_measure,lintegral_map hm (poissonRectangleSigma_inclusion_measurable k)]
  change poissonPMF r k * (∫⁻ z : Fin k→X,F ⟨k,z⟩ ∂Measure.pi (fun _ => μ)) = _
  have hF : Measurable (fun z : Fin k→X => F ⟨k,z⟩) :=
    hm.comp (poissonRectangleSigma_inclusion_measurable k)
  rw [iid_marked_order_factorial μ hc k (fun z => F ⟨k,z⟩) hF (hs k),
    ← mul_assoc,poissonPMF_factorial_cancel]

#print axioms poisson_rectangle_ordered_uncancelled
end AABFluid
