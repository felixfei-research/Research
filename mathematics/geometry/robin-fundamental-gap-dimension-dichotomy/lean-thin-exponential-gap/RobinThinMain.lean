import RobinThinLimit
import RobinNormalizedDomain

open Set Filter MeasureTheory
open scoped Topology
namespace RobinThin

theorem fixed_diameter_thin_robin_exponential_collapse (k : ℕ) {D β C : ℝ}
    (hD : 0<D) (hβ : 0<β) (hC : 0≤C)
    (E₁ E₂ Λ₁ Λ₂ : ℝ→ℝ)
    (hForms : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ σ ψ traceψ gx gy,
      ThinRobinFormInputs k D β C ε ((D/thinRawDiameter k D ε)*β)
        (E₁ ε) (E₂ ε) σ ψ traceψ gx gy)
    (hDilation : ∀ᶠ ε : ℝ in 𝓝[>] 0, Λ₂ ε-Λ₁ ε =
      (D/thinRawDiameter k D ε)^(-2:ℤ) * (E₂ ε-E₁ ε)) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, sSup (domainDistances (normalizedThinDomain k D ε))=D ∧
        0≤Λ₂ ε-Λ₁ ε ∧ Λ₂ ε-Λ₁ ε≤A*Real.exp (-c/Real.sqrt ε) := by
  obtain ⟨A,c,hA,hc,h⟩ := normalized_thin_spectral_gap_exponential k hD hβ hC E₁ E₂ Λ₁ Λ₂ hForms hDilation
  refine ⟨A,c,hA,hc,?_⟩
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hpos,h] with ε hε hgap
  exact ⟨normalized_thin_domain_exact_diameter k hD hε,hgap⟩

end RobinThin
