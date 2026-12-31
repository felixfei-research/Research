import FA1FFlatBlockGapProved
import FA1FNamedEntropyTensor
import FA1FActualFiniteGross
import FA1FLocalEquilibriumRandom

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace FA1FLine

/-- Exact deterministic main theorem, with all four named finite analytic inputs
proved on the actual finite FA states in the imported development. -/
theorem original_FA1f_local_equilibrium_all_densities {q : ℝ} (hq : 0<q) (hQ : q<1)
    (K : Finset ℤ) (j : ℤ) :
    ∃ B c C T : ℝ, 0<B ∧ 0<c ∧ 0<C ∧ 0<T ∧
      ∀ t≥T, ∀ (f : LayoutObs), DependsOn f K → ∀ x : Layout,
        (∃ u : ℤ, x u=true ∧ |(u:ℝ)-(j:ℝ)|≤t/B) →
      |lineLimit q t f x-finiteBernCylinderMean q K f|≤C*‖f‖*Real.exp (-c*t) :=
  actual_FA1f_local_equilibrium_all_densities hq hQ
    (namedFlatBlockGap_proved hq hQ) namedFiniteEntropyVariance_proved
    namedFiniteTensorization_proved namedFiniteSpectralGross_proved K j

/-- Actual arbitrary initial-law estimate, without any independence requirement. -/
theorem original_FA1f_initial_law_error {q : ℝ} (hq : 0<q) (hQ : q<1)
    (K : Finset ℤ) (j : ℤ) :
    ∃ B c C T : ℝ, 0<B ∧ 0<c ∧ 0<C ∧ 0<T ∧
      ∀ t≥T, ∀ (f : LayoutObs), DependsOn f K → ∀ (μ : Measure Layout) [IsProbabilityMeasure μ],
      |actualLineLawCylinder μ q t f-finiteBernCylinderMean q K f|≤
        C*‖f‖*Real.exp (-c*t)+2*‖f‖*initialVacancyTail μ j (t/B) :=
  actual_FA1f_initial_law_error hq hQ
    (namedFlatBlockGap_proved hq hQ) namedFiniteEntropyVariance_proved
    namedFiniteTensorization_proved namedFiniteSpectralGross_proved K j

/-- Every initial law almost surely containing at least one actual vacancy
locally converges to the Bernoulli equilibrium. -/
theorem original_FA1f_initial_law_local_convergence {q : ℝ} (hq : 0<q) (hQ : q<1)
    (K : Finset ℤ) (j : ℤ) (f : LayoutObs) (hF : DependsOn f K)
    (μ : Measure Layout) [IsProbabilityMeasure μ] (H : ∀ᵐ x ∂μ,∃ u : ℤ, x u=true) :
    Tendsto (fun t : ℝ=>actualLineLawCylinder μ q t f) atTop (𝓝 (finiteBernCylinderMean q K f)) :=
  actual_FA1f_initial_law_local_convergence hq hQ
    (namedFlatBlockGap_proved hq hQ) namedFiniteEntropyVariance_proved
    namedFiniteTensorization_proved namedFiniteSpectralGross_proved K j f hF μ H

/-- The literal exponentially localized nearest-vacancy case of the original
theorem, with no restriction to product laws. -/
theorem original_FA1f_initial_law_exponential {q : ℝ} (hq : 0<q) (hQ : q<1)
    (K : Finset ℤ) (j : ℤ) (μ : Measure Layout) [IsProbabilityMeasure μ]
    {a A : ℝ} (ha : 0<a) (hA : 0<A)
    (H : ∀ R≥0,initialVacancyTail μ j R≤A*Real.exp (-a*R)) :
    ∃ c C T : ℝ, 0<c ∧ 0<C ∧ 0<T ∧ ∀ t≥T, ∀ (f : LayoutObs),DependsOn f K →
      |actualLineLawCylinder μ q t f-finiteBernCylinderMean q K f|≤C*‖f‖*Real.exp (-c*t) :=
  actual_FA1f_initial_law_exponential hq hQ
    (namedFlatBlockGap_proved hq hQ) namedFiniteEntropyVariance_proved
    namedFiniteTensorization_proved namedFiniteSpectralGross_proved K j μ ha hA H

#print axioms original_FA1f_local_equilibrium_all_densities
#print axioms original_FA1f_initial_law_error
#print axioms original_FA1f_initial_law_local_convergence
#print axioms original_FA1f_initial_law_exponential
end FA1FLine
