import CriticalRange.LiteralCriticalOccupationUniversal
import CriticalRange.LiteralCriticalGaugeExtension

/-! Complete main manuscript formulation for the original critical
isotropic fBM, with the gauge allowed any extension away from zero. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange

/-- For all represented original laws with fixed (N,d,H), one positive
finite occupation multiplier works for the exact diameter Hausdorff gauge,
independently of its extension away from zero. On a common probability-one
event all Borel occupation identities, completed image measurability,
multiple-preimage measure zero, and positive finite compact range mass
hold. No named auxiliary stochastic premise remains. -/
theorem literal_critical_fbm_main_manuscript
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hH1 : H<1)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (lawX : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧
      ∀ (h : ℝ≥0∞ → ℝ≥0∞) (R : ℝ≥0∞), 0<R → h 0 = 0 →
      (∀ r, 0<r → r≤R → h r = criticalDiameterGauge d r) →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
      (y : Ω' × ParameterEuclidean N → CriticalSpatial d), Measurable y →
      (∀ᵐ ω ∂Q, Continuous (fun t => y (ω,t))) →
      IsLiteralIsotropicFBMFiniteLaw Q y H →
      ∀ᵐ ω ∂Q,
        (∀ (A : Set (ParameterEuclidean N)) (E : Set (CriticalSpatial d)),
          MeasurableSet A → MeasurableSet E →
          NullMeasurableSet (((fun t => y (ω,t)) '' A) ∩ E)
            (Measure.mkMetric h : Measure (CriticalSpatial d)) ∧
          (Measure.mkMetric h : Measure (CriticalSpatial d))
            (((fun t => y (ω,t)) '' A) ∩ E) =
            c * (volume : Measure (ParameterEuclidean N)) (A ∩ (fun t => y (ω,t)) ⁻¹' E)) ∧
        ((Measure.mkMetric h : Measure (CriticalSpatial d))
          {z | ∃ u v : ParameterEuclidean N, u ≠ v ∧ y (ω,u) = z ∧ y (ω,v) = z} = 0) ∧
        (∀ J : Set (ParameterEuclidean N), IsCompact J →
          0 < (volume : Measure (ParameterEuclidean N)) J →
          (Measure.mkMetric h : Measure (CriticalSpatial d)) ((fun t => y (ω,t)) '' J) =
              c * (volume : Measure (ParameterEuclidean N)) J ∧
          0 < (Measure.mkMetric h : Measure (CriticalSpatial d)) ((fun t => y (ω,t)) '' J) ∧
          (Measure.mkMetric h : Measure (CriticalSpatial d)) ((fun t => y (ω,t)) '' J) ≠ ∞) := by
  obtain ⟨c,hc,hcTop,hUniversal⟩ :=
    literal_critical_fbm_universal_occupation_identity hd P x hx hcx H hH0 hH1 hcrit lawX
  refine ⟨c,hc,hcTop,?_⟩
  intro h R hR h0 heq Ω' _ Q _ y hy hcy lawY
  have hm : (Measure.mkMetric h : Measure (CriticalSpatial d)) = criticalDiameterMeasure d :=
    critical_diameter_measure_eq_of_any_small_gauge_extension d h R hR h0 heq
  rw [hm]
  filter_upwards [hUniversal Ω' Q y hy hcy lawY] with ω hh
  refine ⟨hh.1,?_,?_⟩
  · obtain ⟨D,_,hD₀,hSub⟩ := hh.2
    exact measure_mono_null hSub hD₀
  · intro J hJ hJpos
    have hMass : criticalDiameterMeasure d ((fun t => y (ω,t)) '' J) =
        c * (volume : Measure (ParameterEuclidean N)) J := by
      simpa only [inter_univ,preimage_univ] using
        (hh.1 J univ hJ.isClosed.measurableSet MeasurableSet.univ).2
    refine ⟨hMass,?_,?_⟩
    · rw [hMass]
      exact ENNReal.mul_pos hc.ne' hJpos.ne'
    · rw [hMass]
      exact ENNReal.mul_ne_top hcTop hJ.measure_lt_top.ne

#print axioms literal_critical_fbm_main_manuscript

end CriticalRange
