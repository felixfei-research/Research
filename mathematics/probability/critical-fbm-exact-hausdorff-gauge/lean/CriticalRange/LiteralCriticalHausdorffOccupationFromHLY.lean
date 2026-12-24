import CriticalRange.LiteralCriticalHausdorffOccupationFromPittHLY
import CriticalRange.PittFiniteSLNDSpectral

/-! Literal all-Borel critical isotropic fBM occupation identity with
only the named deterministic HLY gamma-zero closed-ball cover budget
left as an external input. This separate source does not change M.
The finite Pitt constant is internally chosen from the spectral proof;
the centered maximal estimate has already been removed in the imported
Vitali wrapper. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange

theorem literal_isotropic_critical_fbm_hausdorff_occupation_identity_of_hly
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N)) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧ ∀ᵐ ω ∂P,
      ∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
        MeasurableSet A → MeasurableSet E →
        NullMeasurableSet (((fun t => x (ω,t)) '' A) ∩ E) (criticalDiameterMeasure d) ∧
        criticalDiameterMeasure d (((fun t => x (ω,t)) '' A) ∩ E) =
          c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => x (ω,t)) ⁻¹' E) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by
    rw [← hcrit]
    exact mul_pos hH0 (Nat.cast_pos.mpr hd)
  have hN : 0 < N := Nat.cast_pos.mp hNreal
  obtain ⟨σ, hσ, hpitt⟩ := pitt_finite_scalar_slnd_euclidean_from_spectral hN hH0 hH1
  have hpitt' : PittFiniteScalarSLND (ParameterEuclidean N) H σ := hpitt
  exact literal_isotropic_critical_fbm_hausdorff_occupation_identity_of_pitt_hly
    hd P x hx hcx H σ hH0 hH1 hσ hcrit law hpitt' hUpper

end CriticalRange
