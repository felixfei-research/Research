import CriticalRange.LiteralCriticalUnitCubeDeterministicMass
import CriticalRange.LiteralCriticalRangeTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The deterministic multiplier is strictly positive by the verified
literal critical range lower bound of the actual unit cube. Its
exact affine normalization applies on a single event to any
prescribed countable collection of translated and scaled cubes.
This is not an uncountable simultaneous identity by itself. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CriticalRange
noncomputable section

theorem volume_literal_critical_unit_cube (N : ℕ) :
    (volume : Measure (ParameterEuclidean N)) (literalCriticalUnitCube N) = 1 := by
  let g : ParameterEuclidean N → (Fin N → ℝ) := WithLp.ofLp
  let B : Set (Fin N → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)
  have hB : MeasurableSet B := (isCompact_univ_pi (fun _ : Fin N => isCompact_Icc)).isClosed.measurableSet
  have hG : MeasurePreserving g volume volume := PiLp.volume_preserving_ofLp (Fin N)
  have he : literalCriticalUnitCube N = g ⁻¹' B := by
    ext u
    change (∀ i : Fin N, u i ∈ Icc (0:ℝ) 1) ↔
      ∀ i ∈ (univ : Set (Fin N)), u i ∈ Icc (0:ℝ) 1
    simp only [mem_univ,true_implies]
  calc
    _ = (Measure.map g volume) B := by rw [he,Measure.map_apply hG.measurable hB]
    _ = (volume : Measure (Fin N → ℝ)) B := by rw [hG.map_eq]
    _ = _ := by
      change (volume : Measure (Fin N → ℝ)) (Set.pi univ (fun _ => Icc (0:ℝ) 1)) = 1
      simp only [volume_pi_pi,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,Finset.prod_const_one]

private theorem literal_critical_affine_cube_mass_ae_constant
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH0 : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H) (c : ℝ≥0∞)
    (hc : ∀ᵐ ω ∂P, literalCriticalMassOnParameterSet x (literalCriticalUnitCube N) ω = c)
    (a : ℝ) (ha : 0<a) (b : ParameterEuclidean N) :
    ∀ᵐ ω ∂P, literalCriticalMassOnParameterSet x
      (literalAffineParameterCell a b (literalCriticalUnitCube N)) ω = ENNReal.ofReal (a^N)*c := by
  let J := literalCriticalUnitCube N
  let K := literalAffineParameterCell a b J
  have hJ : IsCompact J := isCompact_literalCriticalUnitCube N
  have hK : IsCompact K := hJ.image (continuous_const.add (continuous_id.const_smul a))
  let M := literalCriticalMassOnParameterSet x J
  let M' := literalCriticalMassOnParameterSet x K
  let z := ENNReal.ofReal (a^N)
  have hM : AEMeasurable M P :=
    aemeasurable_literal_compact_range_mass hd P x hx J hJ hcx
  have hM' : AEMeasurable M' P :=
    aemeasurable_literal_compact_range_mass hd P x hx K hK hcx
  let Z (ω : Ω) := z*M ω
  have hZ : AEMeasurable Z P := aemeasurable_const.mul hM
  have hlaw : P.map M' = P.map Z :=
    literal_critical_affine_box_mass_law hd P x hx hcx H a law hH0 ha hcrit b J hJ
  have hS : MeasurableSet {m : ℝ≥0∞ | m = z*c} := measurableSet_singleton _
  have hz : ∀ᵐ ω ∂P, Z ω=z*c := hc.mono fun _ h => congrArg (fun Q => z*Q) h
  have hMap : ∀ᵐ m ∂P.map Z, m=z*c := (ae_map_iff hZ hS).2 hz
  have hMap' : ∀ᵐ m ∂P.map M', m=z*c := by rw [hlaw]; exact hMap
  exact (ae_map_iff hM' hS).1 hMap'

/-- There is one strictly positive finite constant for the literal
critical range gauge. For any prescribed countable family of actual
affine parameter cubes, all masses equal the same constant times the
exact parameter volume multiplier on a single event.

The named external inputs are Pitt finite scalar SLND, centered
Hardy–Littlewood weak (1,1), and HLY Eq. (73) finite upper cover.
No equality in law, positivity, or deterministic mass is assumed. -/
theorem literal_critical_positive_deterministic_affine_cube_masses
    {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {d N : ℕ} (hd : 0<d)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H σ : ℝ) (hH0 : 0<H) (hH1 : H<1) (hσ : 0<σ)
    (hcrit : H*(d:ℝ)=(N:ℝ)) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H σ)
    (W : ℝ≥0∞) (hW : 1≤W) (hWTop : W≠∞)
    (hweak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N))
    (a : ι → ℝ) (ha : ∀ i, 0<a i) (b : ι → ParameterEuclidean N) :
    ∃ c : ℝ≥0∞, 0<c ∧ c≠∞ ∧ ∀ᵐ ω ∂P, ∀ i,
      literalCriticalMassOnParameterSet x
        (literalAffineParameterCell (a i) (b i) (literalCriticalUnitCube N)) ω =
        ENNReal.ofReal ((a i)^N)*c := by
  have hN : 0<N := Nat.cast_pos.mp (hcrit ▸ (mul_pos hH0 (Nat.cast_pos.mpr hd)))
  have hv : 0<(volume : Measure (ParameterEuclidean N)) (literalCriticalUnitCube N) := by
    rw [volume_literal_critical_unit_cube]
    exact zero_lt_one
  obtain ⟨c,hcTop,hc⟩ := literal_critical_unit_cube_range_mass_ae_deterministic
    hd P x hx hcx H hH0 hH1 hcrit law hUpper
  obtain ⟨q,hq,hLower⟩ := literal_isotropic_critical_fbm_range_hausdorff_lower
    hd hN P x hx hcx (literalCriticalUnitCube N) (isCompact_literalCriticalUnitCube N)
    hv H σ law hH0 hH1 hσ hcrit hpitt W hW hWTop hweak
  have hqc : ∀ᵐ ω : Ω ∂P, ENNReal.ofReal q ≤ c := by
    filter_upwards [hc,hLower] with ω hω hqω
    exact hqω.trans_eq hω
  obtain ⟨ω,hω⟩ := hqc.exists
  refine ⟨c,(ENNReal.ofReal_pos.mpr hq).trans_le hω,hcTop,eventually_countable_forall.mpr ?_⟩
  intro i
  exact literal_critical_affine_cube_mass_ae_constant hd P x hx hcx H hH0 hcrit law c hc
    (a i) (ha i) (b i)

end
end CriticalRange
