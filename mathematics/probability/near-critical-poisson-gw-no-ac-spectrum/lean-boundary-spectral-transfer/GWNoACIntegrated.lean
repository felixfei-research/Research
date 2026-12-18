import GWNoACGapInput

open scoped ENNReal BigOperators
open Set MeasureTheory Finset
noncomputable section
namespace GWNoAC

theorem no_ac_with_actual_high_energy {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Measure ℝ) [SigmaFinite V]
    (κ C q : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) (hHigh : κ≤4-2*Real.sqrt 3) (hC : 0≤C) (hq : 0≤q) :
    ∃ ε>0, ∀ c s : ℝ, 1<c → c<1+ε → 0<s → s≤1 → s=1-Real.exp (-(c*s)) →
    ∀
    (k : Ω → List ℕ → ℕ) (hm : ∀ p, Measurable (fun ω => k ω p))
    (infinite : List ℕ → Set Ω) (mi : ∀ p, MeasurableSet (infinite p))
    (front back diag : ℝ → Ω → List ℕ → ℂ)
    (mF : ∀ E p, Measurable (fun ω => front E ω p))
    (mDiag : ∀ p, Measurable (fun y : Prod ℝ Ω => diag y.1 y.2 p))
    (ν : ℝ → Measure ℂ) (vProb : ∀ E, IsProbabilityMeasure (ν E))
    (D δ : ℝ → Measure ℝ) (dProb : ∀ E, IsProbabilityMeasure (D E))
    (δProb : ∀ E, IsProbabilityMeasure (δ E))
    (geo : ∀ᵐ E ∂V, Nonempty (ConcreteBoundaryInputs κ C q c s E (D E) (δ E) (ν E)))
    (hEnergy : ∀ᵐ E ∂V,
      (∀ p, Measure.map (fun ω => front E ω p) (P.restrict (infinite p)) = P (infinite p) • ν E) ∧
      (∀ᵐ ω ∂P, (∀ p, existsVertex (k ω) p → ω ∉ infinite p → (front E ω p).im=0) ∧
        (∀ p i, existsVertex (k ω) p → i < k ω p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ (range (k ω p)).erase i,front E ω (p++[j])) *
             back E ω (p++[i]) = -1) ∧
        (∀ p, existsVertex (k ω) p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ range (k ω p),front E ω (p++[j])) *
             diag E ω p = -1)))
    (projection : Ω → F →L[ℂ] F) (basisVec : Ω → List ℕ → F)
    (denseBasis : ∀ᵐ ω ∂P, Dense (↑(Submodule.span ℂ {v | ∃ p, existsVertex (k ω) p ∧ basisVec ω p=v}) : Set F))
    (density : ℝ → Ω → List ℕ → ℝ≥0∞)
    (spectralMass : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ‖projection ω (basisVec ω p)‖^2 = (∫⁻ E, density E ω p ∂V).toReal)
    (spectralDensity : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ∀ᵐ E ∂V, density E ω p = ENNReal.ofReal ((diag E ω p).im/Real.pi)),
    (∀ᵐ ω ∂P, projection ω = 0) ∧
    (∀ A : Set Ω, ∀ᵐ ω ∂P.restrict A, projection ω = 0) := by
  obtain ⟨ε,hε,hMain⟩ := no_ac_from_poisson_boundary (G:=HyperbolicL2) (F:=F) P V κ C q hκ hκ1 hC hq
  refine ⟨ε,hε,?_⟩
  intro c s hc hcε hs hs1 hf k hm infinite mi front back diag mF mDiag ν vProb D δ dProb δProb geo
    hEnergy projection basisVec denseBasis density spectralMass spectralDensity
  have hGeo : ∀ᵐ E ∂V, Nonempty (BoundarySmoothing HyperbolicL2 κ C q c s E (D E) (δ E) (ν E)) := by
    filter_upwards [geo] with E hE
    obtain ⟨S⟩ := hE
    exact ⟨concrete_to_Boundary hHigh S⟩
  exact hMain c s hc hcε hs hs1 hf k hm infinite mi front back diag mF mDiag ν vProb D δ dProb δProb hGeo
    hEnergy projection basisVec denseBasis density spectralMass spectralDensity

#print axioms no_ac_with_actual_high_energy
end GWNoAC
