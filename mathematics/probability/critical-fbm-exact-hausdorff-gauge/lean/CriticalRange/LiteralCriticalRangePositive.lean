import CriticalRange.LiteralCriticalRangeTheorem
import CriticalRange.LiteralCenteredHLVitali
import CriticalRange.PittFiniteSLNDSpectral

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange

/-- The first numbered theorem of the approved manuscript: positivity for the
actual range on any fixed compact positive-volume parameter set. Both textbook
inputs are discharged by exact separately checked Lean proofs. This does not
assert the separate finite upper bound or all-Borel occupation corollary. -/
theorem literal_isotropic_critical_fbm_range_hausdorff_positive
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0 < d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hJpos : 0 < (volume : Measure (ParameterEuclidean N)) J)
    (H : ℝ) (hH0 : 0 < H) (hH1 : H < 1)
    (hcrit : H * (d : ℝ) = (N : ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ b : ℝ, 0 < b ∧ ∀ᵐ ω ∂P,
      ENNReal.ofReal b ≤ criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by
    rw [← hcrit]
    exact mul_pos hH0 (Nat.cast_pos.mpr hd)
  have hN : 0 < N := Nat.cast_pos.mp hNreal
  obtain ⟨σ, hσ, hpitt⟩ := pitt_finite_scalar_slnd_euclidean_from_spectral hN hH0 hH1
  have hpitt' : PittFiniteScalarSLND (ParameterEuclidean N) H σ := hpitt
  obtain ⟨W, hW, hWT, hWeak⟩ := literal_centered_maximal_has_weak_one_one_vitali d
  exact literal_isotropic_critical_fbm_range_hausdorff_lower
    hd hN P x hx hcx J hJ hJpos H σ law hH0 hH1 hσ hcrit hpitt' W hW hWT hWeak

#print axioms literal_isotropic_critical_fbm_range_hausdorff_positive

end CriticalRange

#check CriticalRange.literal_isotropic_critical_fbm_range_hausdorff_positive
