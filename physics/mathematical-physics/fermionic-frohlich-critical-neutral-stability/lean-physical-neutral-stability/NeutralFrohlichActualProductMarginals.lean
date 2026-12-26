import NeutralFrohlichActualRawProbeNormalization

/-! Actual product marginal identities. This does the scalar integration
in the conditional physical fibre, with a genuine measure-preserving
coordinate reordering supplied by the state realization. No separately
assumed near/anchor integral equality. The realization of all L²
Hilbert profiles from an antisymmetric N-body Fock-valued state is
still separate. -/
noncomputable section
open Set MeasureTheory Filter
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {A B Ω E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
  [NormedAddCommGroup E]

/-- Product marginal Fubini for a physical probe coordinate and all
other frozen and unfrozen variables. -/
theorem physical_weighted_marginal_fubini (ν : Measure A) [SFinite ν]
    (η : Measure B) [SFinite η] (g : A → PhysSpace → B → ℝ)
    (w : A → PhysSpace → ℝ)
    (h : Integrable (fun p : A × (PhysSpace × B) => w p.1 p.2.1 * g p.1 p.2.1 p.2.2)
      (ν.prod (volume.prod η))) :
    (∫ p : A × (PhysSpace × B), w p.1 p.2.1 * g p.1 p.2.1 p.2.2
      ∂ν.prod (volume.prod η)) =
      ∫ a,∫ y : PhysSpace,w a y*(∫ z,g a y z ∂η) ∂volume ∂ν := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [(integrable_prod_iff h.aestronglyMeasurable).mp h |>.1] with a ha
  rw [integral_prod _ ha]
  simp_rw [integral_const_mul]

/-- The physical probe identity on a product chart into the full
state. This uses the actual norm-squared state and weighted marginal
of it. The chart's measure preservation and its anchor/probe coordinate
identifications are geometric hypotheses, not an assumed integral
identity. -/
theorem physical_probe_state_marginal
    {n : ℕ} (ν : Measure A) [SFinite ν] (η : Measure B) [SFinite η]
    (μ : Measure Ω) (e : A × (PhysSpace × B) ≃ᵐ Ω)
    (he : MeasurePreserving e (ν.prod (volume.prod η)) μ)
    (ψ : Ω → E) (hψ : Measurable (stateDensity ψ))
    (a : A → Fin n → PhysSpace) (W : Ω → ℝ)
    (hW : ∀ p, W (e p) = nearestAnchorWeight (a p.1) p.2.1)
    (hI : Integrable (fun X => W X*‖ψ X‖^2) μ) :
    (∫ X,W X ∂stateMeasure μ ψ) =
      ∫ z,∫ y : PhysSpace,nearestAnchorWeight (a z) y*
        (∫ t,‖ψ (e (z,(y,t)))‖^2 ∂η) ∂volume ∂ν := by
  rw [stateMeasure_integral μ ψ hψ W,←he.integral_comp e.measurableEmbedding]
  have hInt := he.integrable_comp_of_integrable hI
  simp only [Function.comp_def,hW] at hInt ⊢
  exact physical_weighted_marginal_fubini ν η
    (fun z y t => ‖ψ (e (z,(y,t)))‖^2) (fun z y => nearestAnchorWeight (a z) y) hInt

/-- The anchor-only marginal needs only one genuine product chart.
Its inner mass is the norm-squared state integrated over the entire
unfrozen configuration. -/
theorem physical_anchor_state_marginal
    {n : ℕ} (ν : Measure A) [SFinite ν] (η : Measure B) [SFinite η]
    (μ : Measure Ω) (e : A × B ≃ᵐ Ω)
    (he : MeasurePreserving e (ν.prod η) μ)
    (ψ : Ω → E) (hψ : Measurable (stateDensity ψ))
    (a : A → Fin n → PhysSpace) (W : Ω → ℝ)
    (hW : ∀ p, W (e p) = allAnchorInversePenalty (a p.1))
    (hI : Integrable (fun X => W X*‖ψ X‖^2) μ) :
    (∫ X,W X ∂stateMeasure μ ψ) =
      ∫ z,allAnchorInversePenalty (a z)*(∫ t,‖ψ (e (z,t))‖^2 ∂η) ∂ν := by
  rw [stateMeasure_integral μ ψ hψ W,←he.integral_comp e.measurableEmbedding]
  have hInt := he.integrable_comp_of_integrable hI
  simp only [Function.comp_def,hW] at hInt ⊢
  rw [integral_prod _ hInt]
  simp_rw [integral_const_mul]

/-- Same calculation for the real norm-square of a physical coordinate
derivative; no probability normalization enters this kinetic integral. -/
theorem physical_kinetic_state_marginal
    (ν : Measure A) [SFinite ν] (η : Measure B) [SFinite η]
    (μ : Measure Ω) (e : A × (PhysSpace × B) ≃ᵐ Ω)
    (he : MeasurePreserving e (ν.prod (volume.prod η)) μ)
    (D : Ω → E) (hI : Integrable (fun X => ‖D X‖^2) μ) :
    (∫ X,‖D X‖^2 ∂μ) =
      ∫ z,∫ y : PhysSpace,∫ t,‖D (e (z,(y,t)))‖^2 ∂η ∂volume ∂ν := by
  have hh := physical_weighted_marginal_fubini ν η (fun z y t => ‖D (e (z,(y,t)))‖^2)
    (fun _ _ => 1) (by simpa [Function.comp_def] using he.integrable_comp_of_integrable hI)
  rw [←he.integral_comp e.measurableEmbedding]
  simpa [Function.comp_def] using hh
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.physical_weighted_marginal_fubini
#print axioms NeutralFrohlichGram.physical_probe_state_marginal
#print axioms NeutralFrohlichGram.physical_anchor_state_marginal
#print axioms NeutralFrohlichGram.physical_kinetic_state_marginal

