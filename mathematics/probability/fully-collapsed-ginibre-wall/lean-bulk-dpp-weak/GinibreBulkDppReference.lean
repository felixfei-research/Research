import GinibreBulkDppFeature
import GinibreEdgeWeakConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real ComplexConjugate
namespace GinibreWall
noncomputable section

abbrev BulkWallXY := ℝ × ℝ
abbrev BulkWallCountState := StripWeakState BulkWallXY

/-- The reference is a single random locally finite measure; each compact
restriction is a genuine finite counting measure on that same sample. -/
structure BulkProjectionDppLaw (m : Measure BulkWallXY) (K : BulkWallXY → BulkWallXY → ℂ) where
  law : Measure (Measure BulkWallXY)
  probability : IsProbabilityMeasure law
  window : Set BulkWallXY → Measure BulkWallXY → BulkWallCountState
  window_measurable : ∀ S : Set BulkWallXY, IsCompact S → Measurable (window S)
  window_value : ∀ S : Set BulkWallXY, IsCompact S → ∀ᵐ c ∂law,
    ((show FiniteMeasure BulkWallXY from window S c) : Measure BulkWallXY) = c.restrict S
  window_finite_count : ∀ S : Set BulkWallXY, IsCompact S → ∀ᵐ c ∂law,
    ∃ j : ℕ, window S c ∈ stripWeakSector S j
  generating : ∀ S : Set BulkWallXY, IsCompact S →
    ∀ f : BoundedContinuousFunction BulkWallXY NNReal,
      (∫ c, ((stripWeakProbe f (window S c)):ℂ) ∂law) =
      bulkFredholmSeries (m.restrict S)
        (bulkPhysicalLaplaceWeight (S.indicator (fun p => (f p:ℝ)))) K

/-- Generic feature-factorization form of the standard projection DPP
existence theorem. The square-integrable local features give locally
Hilbert–Schmidt restrictions of the isometry, hence a locally trace-class
positive contraction; the independent DPP existence/PGF theorem supplies
the reference law. This interface contains no finite random-matrix model
and no convergence hypothesis. -/
def BulkClassicalProjectionDpp : Prop :=
  ∀ (m : Measure BulkWallXY) [IsLocallyFiniteMeasure m]
    (σ : Measure ℝ) [IsFiniteMeasure σ] (E : BulkWallXY → ℝ → ℂ)
    (K : BulkWallXY → BulkWallXY → ℂ),
    Continuous (fun z : BulkWallXY × ℝ => E z.1 z.2) →
    (∀ (g : ℝ → ℂ), Measurable g → MemLp g 2 σ →
      (∫⁻ x, ENNReal.ofReal (‖∫ p, E x p*g p ∂σ‖^2) ∂m) =
        ∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂σ) →
    (∀ S : Set BulkWallXY, IsCompact S →
      (∫⁻ x, ∫⁻ p, ENNReal.ofReal (‖E x p‖^2) ∂σ ∂m.restrict S) < ∞) →
    (∀ x z, K x z = ∫ p, E x p * conj (E z p) ∂σ) →
    Nonempty (BulkProjectionDppLaw m K)

lemma bulkHalfPlane_eq_volume_restrict :
    bulkHalfPlane = (volume : Measure BulkWallXY).restrict (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
  unfold bulkHalfPlane
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem bulkHalfPlane_compact_le_volume (S : Set BulkWallXY) :
    bulkHalfPlane S ≤ (volume : Measure BulkWallXY) S := by
  rw [bulkHalfPlane_eq_volume_restrict]
  exact Measure.restrict_le_self S

theorem bulkHalfPlane_compact_finite (S : Set BulkWallXY) (hS : IsCompact S) :
    bulkHalfPlane S < ∞ := (bulkHalfPlane_compact_le_volume S).trans_lt hS.measure_lt_top

theorem bulkActual_projection_dpp_reference (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HP : BulkWallClassicalPlancherel) (HD : BulkClassicalProjectionDpp) :
    Nonempty (BulkProjectionDppLaw bulkHalfPlane (fun x z =>
      bulkPrintedKernel y a x.1 x.2 z.1 z.2)) := by
  let σ := volume.restrict (bulkMomentumInterval y)
  letI : IsFiniteMeasure σ := ⟨by
    simp [σ,bulkMomentumInterval,Real.volume_Ioo]⟩
  letI : IsLocallyFiniteMeasure bulkHalfPlane := by
    rw [bulkHalfPlane_eq_volume_restrict]
    infer_instance
  apply HD bulkHalfPlane σ (bulkWallPhysicalFeature y a)
  · unfold bulkWallPhysicalFeature bulkWallFeature bulkWallNormalAmplitude
    fun_prop
  · exact bulkWallPhysicalFeature_isometry y a ha HP
  · exact fun S hS => bulkWallPhysicalFeature_local_trace y a ha S hS.isClosed.measurableSet
      (bulkHalfPlane_compact_finite S hS)
  · exact bulkPrintedKernel_eq_physical_feature_Gram y a ha

#print axioms bulkActual_projection_dpp_reference
end
end GinibreWall
