import CriticalRange.LiteralCriticalHausdorffOccupationIdentity
import CriticalRange.LiteralCenteredHLVitali

/-!
# The literal isotropic critical fBM occupation identity with the centered
weak (1,1) input discharged using the standalone Vitali proof.

The original all-Borel theorem is unchanged. Pitt's finite residual
bound and the HLY gamma-zero covering input remain explicit hypotheses.
-/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange

theorem literal_isotropic_critical_fbm_hausdorff_occupation_identity_of_pitt_hly
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H σ : ℝ) (hH0 : 0<H) (hH1 : H<1) (hσ : 0<σ)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H σ)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N)) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧ ∀ᵐ ω ∂P,
      ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
        MeasurableSet A → MeasurableSet E →
        NullMeasurableSet (((fun t => x (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
          c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E) := by
  obtain ⟨W, hW, hWTop, hWeak⟩ :=
    literal_centered_maximal_has_weak_one_one_vitali d
  exact literal_isotropic_critical_fbm_hausdorff_occupation_identity
    hd P x hx hcx H σ hH0 hH1 hσ hcrit law hpitt W hW hWTop hWeak hUpper

end CriticalRange
