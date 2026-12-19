import MuellerFiniteTensorTests
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair

variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : ℕ}

def normalizedPairLaw (μ : Measure Ω) (u : Ω → Measure (Euc d)) : Measure (PairE (d:=d)) :=
  (physicalPairLaw μ u).map (physicalToNormal d)

theorem normalized_tensor_equation_from_stochastic_data
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → Ω → Measure (Euc d)) (u₀ : Measure (Euc d))
    [∀ t w, SFinite (u t w)] [SFinite u₀]
    (hu : ∀ t, Measurable fun w => (u t w).prod (u t w))
    (f g : Euc d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hdf : Measurable (laplacian f)) (hdg : Measurable (laplacian g))
    (p κ : ℝ)
    (A B : ScalarTest μ T) (P : ProductItoData μ T A B)
    (h₀f : A.m₀ = ∫ x,f x ∂u₀) (h₀g : B.m₀ = ∫ x,g x ∂u₀)
    (hObsA : ∀ t w, A.obs w t = ∫ x,f x ∂u t w)
    (hObsB : ∀ t w, B.obs w t = ∫ x,g x ∂u t w)
    (hDriftA : ∀ t w, A.drift w t = ∫ x,laplacian f x ∂u t w)
    (hDriftB : ∀ t w, B.drift w t = ∫ x,laplacian g x ∂u t w)
    (hBracket : ∀ t w, P.cross w t = ∫ z, tensorTest f g z
      ∂((u t w).prod (u t w)).withDensity (physicalSingular p κ))
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (hCross : Integrable (Function.uncurry P.cross) (μ.prod (timeMeasure t)))
    (hTest : Integrable (tensorTest f g) (physicalPairLaw μ (u t)))
    (hTests : ∀ᵐ s ∂timeMeasure t,
       Integrable (tensorTest (laplacian f) g) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f (laplacian g)) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f g) ((physicalPairLaw μ (u s)).withDensity (physicalSingular p κ))) :
    (∫ z,physicallyNormalizedTensor f g z ∂normalizedPairLaw μ (u t)) =
      (∫ z,physicallyNormalizedTensor f g z ∂(u₀.prod u₀).map (physicalToNormal d)) +
      ∫ s, (1/2)*(∫ z,laplacian (physicallyNormalizedTensor f g) z ∂normalizedPairLaw μ (u s)) +
        (∫ z,physicallyNormalizedTensor f g z
          ∂(normalizedPairLaw μ (u s)).withDensity (actualPairSingular p κ)) ∂timeMeasure t := by
  have hV : Measurable (physicalSingular (d:=d) p κ) := by
    have h := (actualPairSingular_measurable (d:=d) p κ).comp (physicalToNormal d).measurable
    rw [show physicalSingular (d:=d) p κ = actualPairSingular p κ ∘ physicalToNormal d by
      funext z; exact (physical_singular_coordinate_readout p κ z).symm]
    exact h
  have hm := actual_pair_tensor_equation μ T hT u u₀ hu f g (laplacian f) (laplacian g)
    hf.continuous.measurable hg.continuous.measurable hdf hdg (physicalSingular p κ) hV
    A B P h₀f h₀g hObsA hObsB hDriftA hDriftB hBracket t ht hCross hTest hTests
  have hRead (ν : Measure (Euc d × Euc d)) :
      (∫ z,physicallyNormalizedTensor f g z ∂ν.map (physicalToNormal d)) =
        ∫ z,tensorTest f g z ∂ν := by
    rw [integral_map_equiv]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp [physicallyNormalizedTensor]
  unfold normalizedPairLaw
  rw [hRead,hRead,hm]
  congr 1
  apply integral_congr_ae
  filter_upwards [hTests] with s hs
  rw [← physical_singular_pushforward p κ,hRead,integral_map_equiv]
  have hLap : (∫ z,laplacian (physicallyNormalizedTensor f g) (physicalToNormal d z)
                    ∂physicalPairLaw μ (u s)) =
      (∫ z,tensorTest (laplacian f) g z + tensorTest f (laplacian g) z ∂physicalPairLaw μ (u s)) :=
    integral_congr_ae (Eventually.of_forall (normalized_tensor_kinetic f g hf hg))
  rw [hLap,integral_add hs.1 hs.2.1]

#print axioms normalized_tensor_equation_from_stochastic_data
end
end MuellerMartingale
