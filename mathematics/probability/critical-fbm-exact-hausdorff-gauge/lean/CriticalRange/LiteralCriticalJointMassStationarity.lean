import CriticalRange.LiteralCriticalAffineFamilyMassLaw
import CriticalRange.LiteralCriticalBoxMassMixing
import CriticalRange.LiteralCriticalAffineTiling
import Mathlib.Probability.Moments.Covariance

/-! Actual translated box-mass covariance depends only on the lag:
the true common-translate two-box law, not separate one-box laws,
transports the product integral. Also transport the explicit HLY
canonical bound, without asserting one event over all real shifts. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace CriticalRange
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}

/-- The actual translated pair covariance is exactly the lag kernel at
zero. No additional stationarity premise beyond the true fBM law. -/
theorem literal_critical_translated_box_mass_covariance_lag
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (b k : ParameterEuclidean N) :
    cov[literalCriticalTranslatedBoxMass x J b,literalCriticalTranslatedBoxMass x J (b+k);P] =
      cov[literalCriticalTranslatedBoxMass x J 0,literalCriticalTranslatedBoxMass x J k;P] := by
  let Q (c : ParameterEuclidean N) : Set (ParameterEuclidean N) := (fun v => c+v) '' J
  have hQ (c : ParameterEuclidean N) : IsCompact (Q c) := hJ.image (continuous_const.add continuous_id)
  let U (i : Bool) := Q (if i then k else 0)
  have hU (i : Bool) : IsCompact (U i) := hQ _
  let F (c : ParameterEuclidean N) (ω : Ω) (i : Bool) : ℝ≥0∞ :=
    literalCriticalMassOnParameterSet x (Q (if i then c+k else c)) ω
  have hF (c : ParameterEuclidean N) : AEMeasurable (F c) P := by
    refine aemeasurable_pi_lambda (F c) (fun i => ?_)
    exact aemeasurable_literal_compact_range_mass hd P x hx _ (hQ _) hcx
  have hCells (i : Bool) : (fun t : ParameterEuclidean N => b+(1:ℝ) • t) '' U i =
      Q (if i then b+k else b) := by
    cases i <;> simp only [U,Q,Bool.false_eq_true,↓reduceIte,
      image_image,Function.comp_def,one_smul,add_assoc,zero_add]
  have hLaw : P.map (F b) = P.map (F 0) := by
    have h := literal_critical_affine_family_mass_joint_law hd P x hx hcx H 1 hH zero_lt_one
      hcrit law b U hU
    have hLeft : literalCriticalFamilyRangeMass x
        (fun i => (fun t : ParameterEuclidean N => b+(1:ℝ) • t) '' U i) = F b := by
      funext ω i
      change criticalDiameterMeasure d ((fun u => x (ω,u)) ''
        ((fun t : ParameterEuclidean N => b+(1:ℝ) • t) '' U i)) =
        criticalDiameterMeasure d ((fun u => x (ω,u)) '' Q (if i then b+k else b))
      rw [hCells]
    have hRight : (fun (ω : Ω) (i : Bool) =>
        ENNReal.ofReal ((1:ℝ)^N)*literalCriticalFamilyRangeMass x U ω i) = F 0 := by
      funext ω i
      simp only [one_pow,ENNReal.ofReal_one,one_mul,F,U,literalCriticalFamilyRangeMass,
        literalCriticalMassOnParameterSet,zero_add]
    rwa [hLeft,hRight] at h
  let g₀ (v : Bool → ℝ≥0∞) := (v false).toReal
  let g₁ (v : Bool → ℝ≥0∞) := (v true).toReal
  have hg₀ : Measurable g₀ := (measurable_pi_apply false).ennreal_toReal
  have hg₁ : Measurable g₁ := (measurable_pi_apply true).ennreal_toReal
  have hCov (c : ParameterEuclidean N) :
      cov[g₀,g₁;P.map (F c)] =
        cov[literalCriticalTranslatedBoxMass x J c,literalCriticalTranslatedBoxMass x J (c+k);P] := by
    have h := covariance_map_fun hg₀.aestronglyMeasurable hg₁.aestronglyMeasurable (hF c)
    simpa only [F,Q,g₀,g₁,literalCriticalMassOnParameterSet,literalCriticalTranslatedBoxMass,
      Bool.false_eq_true,↓reduceIte] using h
  calc
    _ = cov[g₀,g₁;P.map (F b)] := (hCov b).symm
    _ = cov[g₀,g₁;P.map (F 0)] := by rw [hLaw]
    _ = _ := by rw [hCov 0,zero_add]

/-- One deterministic finite HLY bound for every fixed translate;
the negligible event may depend on the shift. This exact quantifier
order suffices to aggregate any finite lattice or countable grid. -/
theorem literal_critical_translated_raw_box_mass_uniform_bound
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hUpper : HLYGammaZeroExternalCoverBound P x J) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b : ParameterEuclidean N,
      ∀ᵐ ω ∂P, literalCriticalMassOnParameterSet x
        (literalAffineParameterCell 1 b J) ω ≤ C := by
  obtain ⟨C,hC,hBudget⟩ := hUpper
  refine ⟨C,hC,?_⟩
  let M := literalCriticalMassOnParameterSet x J
  have hBase : ∀ᵐ ω ∂P, M ω ≤ C :=
    hBudget.mono fun _ hω => literal_diameter_measure_le_hly_closed_ball_cover_budget hd _ C hω
  have hM : AEMeasurable M P :=
    aemeasurable_literal_compact_range_mass hd P x hx J hJ hcx
  have hMeas : MeasurableSet {z : ℝ≥0∞ | z≤C} := measurableSet_Iic
  have hMap : ∀ᵐ z ∂P.map M, z≤C := (ae_map_iff hM hMeas).2 hBase
  intro b
  let M' := literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J)
  have hJ' : IsCompact (literalAffineParameterCell 1 b J) :=
    hJ.image (continuous_const.add (continuous_id.const_smul (1:ℝ)))
  have hM' : AEMeasurable M' P :=
    aemeasurable_literal_compact_range_mass hd P x hx _ hJ' hcx
  have hL : P.map M' = P.map M := by
    have h := literal_critical_affine_box_mass_law hd P x hx hcx H 1 law hH zero_lt_one hcrit b J hJ
    simpa only [M,M',literalCriticalMassOnParameterSet,literalAffineParameterCell,
      one_pow,ENNReal.ofReal_one,one_mul] using h
  have hMap' : ∀ᵐ z ∂P.map M', z≤C := by rw [hL]; exact hMap
  exact (ae_map_iff hM' hMeas).1 hMap' 

end
end CriticalRange
