import CriticalRange.LiteralCriticalGridAverageLaw
import CriticalRange.LiteralCriticalJointMassStationarity
import Mathlib.Probability.Moments.Variance

/-! Actual real variance identity for the original literal critical
Hausdorff unit-cube mass. Finiteness of every lattice term follows
from the common named HLY bound transported through actual laws.
Then ENNReal-to-real is legitimate on the entire finite sum, and
the variance of that normalized original-process sum expands into
its actual spatial lag covariance kernel. -/

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace CriticalRange
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d N : ℕ}

theorem literal_critical_one_translated_mass_toReal
    (x : Ω × ParameterEuclidean N → CriticalSpatial d)
    (J : Set (ParameterEuclidean N)) (b : ParameterEuclidean N) (ω : Ω) :
    (literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J) ω).toReal =
      literalCriticalTranslatedBoxMass x J b ω := by
  simp only [literalCriticalMassOnParameterSet,literalAffineParameterCell,
    literalCriticalTranslatedBoxMass,one_smul]

theorem aemeasurable_literal_critical_one_translated_mass
    (hd : 0<d) (P : Measure Ω)
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J) (b : ParameterEuclidean N) :
    AEMeasurable (literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J)) P := by
  have hJ' : IsCompact (literalAffineParameterCell 1 b J) :=
    hJ.image (continuous_const.add (continuous_id.const_smul (1:ℝ)))
  exact aemeasurable_literal_compact_range_mass hd P x hx _ hJ' hcx

theorem literal_critical_translated_box_real_mass_bounded_memLp
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (b : ParameterEuclidean N)
    (hBound : ∀ᵐ ω ∂P, literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J) ω ≤ C) :
    MemLp (literalCriticalTranslatedBoxMass x J b) 2 P := by
  let Z := literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J)
  have hm : AEMeasurable Z P :=
    aemeasurable_literal_critical_one_translated_mass hd P x hx hcx J hJ b
  have hmR : AEMeasurable (literalCriticalTranslatedBoxMass x J b) P := by
    refine hm.ennreal_toReal.congr ?_
    exact Filter.Eventually.of_forall (literal_critical_one_translated_mass_toReal x J b)
  refine MemLp.of_bound hmR.aestronglyMeasurable C.toReal ?_
  filter_upwards [hBound] with ω hw
  rw [← literal_critical_one_translated_mass_toReal x J b ω,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hC hw

/-- Actual base box covariance kernel is bounded above uniformly, from
the common raw HLY envelope and finite-measure integrability. -/
theorem literal_critical_box_mass_covariance_lag_bounded
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (J : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hUpper : HLYGammaZeroExternalCoverBound P x J) :
    ∃ B : ℝ, 0≤B ∧ ∀ k : ParameterEuclidean N,
      cov[literalCriticalTranslatedBoxMass x J 0,literalCriticalTranslatedBoxMass x J k;P] ≤ B := by
  obtain ⟨C,hC,hRaw⟩ :=
    literal_critical_translated_raw_box_mass_uniform_bound hd P x hx hcx H hH hcrit law J hJ hUpper
  let M := literalCriticalTranslatedBoxMass x J
  let S := C.toReal
  have hS : 0≤S := ENNReal.toReal_nonneg
  have hMnon (b : ParameterEuclidean N) (ω : Ω) : 0≤M b ω := ENNReal.toReal_nonneg
  have hMp (b : ParameterEuclidean N) : MemLp (M b) 2 P :=
    literal_critical_translated_box_real_mass_bounded_memLp hd P x hx hcx J hJ C hC b (hRaw b)
  have hInt (b : ParameterEuclidean N) : Integrable (M b) P := (hMp b).integrable (by norm_num)
  have hBound (b : ParameterEuclidean N) : ∀ᵐ ω ∂P, M b ω≤S := by
    filter_upwards [hRaw b] with ω hw
    rw [show M b ω = (literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J) ω).toReal
      from (literal_critical_one_translated_mass_toReal x J b ω).symm]
    exact ENNReal.toReal_mono hC hw
  let Av (b : ParameterEuclidean N) := ∫ ω, M b ω ∂P
  have hAn (b : ParameterEuclidean N) : 0≤Av b := integral_nonneg (hMnon b)
  have hAl (b : ParameterEuclidean N) : Av b≤S := by
    calc
      _ ≤ ∫ _ω : Ω, S ∂P := integral_mono_ae (hInt b) (integrable_const S) (hBound b)
      _ = S := by simp [measureReal_univ_eq_one]
  have hCentered (b : ParameterEuclidean N) : ∀ᵐ ω ∂P, |M b ω-Av b|≤S := by
    filter_upwards [hBound b] with ω hω
    apply abs_le.mpr
    constructor <;> linarith only [hMnon b ω,hω,hAn b,hAl b]
  refine ⟨S^2,sq_nonneg _,fun k => ?_⟩
  have hI (b : ParameterEuclidean N) : MemLp (fun ω => M b ω-Av b) 2 P :=
    (hMp b).sub (memLp_const _)
  have hProd : Integrable (fun ω => (M 0 ω-Av 0)*(M k ω-Av k)) P :=
    (hI 0).integrable_mul (hI k)
  have hP : ∀ᵐ ω ∂P, (M 0 ω-Av 0)*(M k ω-Av k)≤S^2 := by
    filter_upwards [hCentered 0,hCentered k] with ω hω hω'
    calc
      _ ≤ |(M 0 ω-Av 0)*(M k ω-Av k)| := le_abs_self _
      _ ≤ S*S := by rw [abs_mul]; exact mul_le_mul hω hω' (abs_nonneg _) hS
      _ = S^2 := (pow_two S).symm
  change (∫ ω, (M 0 ω-Av 0)*(M k ω-Av k) ∂P)≤_
  calc
    _ ≤ ∫ _ω : Ω, S^2 ∂P := integral_mono_ae hProd (integrable_const _) hP
    _ = _ := by simp [measureReal_univ_eq_one]

/-- Exact variance of the actual real unit-cube mass as the normalised
lattice double sum of the actual lag covariance. No numerical
decay or bounded-neighbor estimate is used in this identity itself. -/
theorem literal_critical_unit_cube_mass_variance_eq_grid_covariance
    (hd : 0<d) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (H : ℝ) (hH : 0<H) (hcrit : H*(d:ℝ)=(N:ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hUpper : HLYGammaZeroExternalCoverBound P x (literalCriticalUnitCube N))
    (n : ℕ) (hn : 0<n) :
    Var[fun ω => (literalCriticalMassOnParameterSet x (literalCriticalUnitCube N) ω).toReal;P] =
      (((n:ℝ)⁻¹)^N)^2 * ∑ p : Fin N → Fin n, ∑ q : Fin N → Fin n,
        cov[literalCriticalTranslatedBoxMass x (literalCriticalUnitCube N) 0,
          literalCriticalTranslatedBoxMass x (literalCriticalUnitCube N)
            (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p);P] := by
  let I := Fin N → Fin n
  let J := literalCriticalUnitCube N
  have hJ : IsCompact J := isCompact_literalCriticalUnitCube N
  let M := literalCriticalTranslatedBoxMass x J
  let raw := literalCriticalMassOnParameterSet x J
  let rawT (b : ParameterEuclidean N) :=
    literalCriticalMassOnParameterSet x (literalAffineParameterCell 1 b J)
  let s : ℝ := ((n:ℝ)⁻¹)^N
  have hs : 0≤s := pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  let R (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal s * ∑ j : I, rawT (literalCriticalLatticeOrigin j) ω
  let X (ω : Ω) : ℝ := (raw ω).toReal
  let Y (ω : Ω) : ℝ := s*∑ j : I, M (literalCriticalLatticeOrigin j) ω
  have hraw : AEMeasurable raw P :=
    aemeasurable_literal_compact_range_mass hd P x hx J hJ hcx
  have hrt (b : ParameterEuclidean N) : AEMeasurable (rawT b) P :=
    aemeasurable_literal_critical_one_translated_mass hd P x hx hcx J hJ b
  have hsum : AEMeasurable (fun ω => ∑ j : I, rawT (literalCriticalLatticeOrigin j) ω) P := by
    have he : (fun ω => ∑ j : I, rawT (literalCriticalLatticeOrigin j) ω) =
        (∑ j : I, rawT (literalCriticalLatticeOrigin j)) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [he]
    exact Finset.aemeasurable_sum (Finset.univ : Finset I)
      (fun j _ => hrt (literalCriticalLatticeOrigin j))
  have hR : AEMeasurable R P := aemeasurable_const.mul hsum
  have hRawLaw : P.map raw = P.map R :=
    literal_critical_unit_cube_mass_eq_grid_average_in_law hd P x hx hcx H law hH hcrit hUpper n hn
  obtain ⟨C,hC,hCT⟩ :=
    literal_critical_translated_raw_box_mass_uniform_bound hd P x hx hcx H hH hcrit law J hJ hUpper
  have hF (j : I) : ∀ᵐ ω ∂P, rawT (literalCriticalLatticeOrigin j) ω ≠ ∞ :=
    (hCT (literalCriticalLatticeOrigin j)).mono fun _ h => ne_top_of_le_ne_top hC h
  have hYR : (ENNReal.toReal ∘ R) =ᵐ[P] Y := by
    filter_upwards [eventually_countable_forall.mpr hF] with ω hω
    change (ENNReal.ofReal s * ∑ j : I, rawT (literalCriticalLatticeOrigin j) ω).toReal =
      s*∑ j : I, M (literalCriticalLatticeOrigin j) ω
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs,ENNReal.toReal_sum (fun j _ => hω j)]
    simp only [rawT,M,literal_critical_one_translated_mass_toReal]
  have hX : AEMeasurable X P := hraw.ennreal_toReal
  have hY : AEMeasurable Y P := hR.ennreal_toReal.congr hYR
  have hEq : P.map X = P.map Y := by
    calc
      _ = (P.map raw).map ENNReal.toReal :=
        (AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_toReal.aemeasurable hraw).symm
      _ = (P.map R).map ENNReal.toReal := by rw [hRawLaw]
      _ = P.map (ENNReal.toReal ∘ R) :=
        AEMeasurable.map_map_of_aemeasurable ENNReal.measurable_toReal.aemeasurable hR
      _ = _ := Measure.map_congr hYR
  have hV : Var[X;P] = Var[Y;P] := by
    rw [← variance_id_map hX,← variance_id_map hY,hEq]
  have hLp (j : I) : MemLp (M (literalCriticalLatticeOrigin j)) 2 P :=
    literal_critical_translated_box_real_mass_bounded_memLp hd P x hx hcx J hJ C hC _
      (hCT (literalCriticalLatticeOrigin j))
  have hLag (p q : I) :
      cov[M (literalCriticalLatticeOrigin p),M (literalCriticalLatticeOrigin q);P] =
      cov[M 0,M (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p);P] := by
    have hAdd : literalCriticalLatticeOrigin p+
        (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p) =
        literalCriticalLatticeOrigin q := by abel
    simpa only [M,hAdd] using literal_critical_translated_box_mass_covariance_lag hd P x hx hcx
      H hH hcrit law J hJ (literalCriticalLatticeOrigin p)
        (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p)
  change Var[X;P] = s^2 * ∑ p : I, ∑ q : I,
    cov[M 0,M (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p);P]
  rw [hV]
  dsimp only [Y]
  rw [variance_mul,variance_fun_sum hLp]
  simp_rw [hLag]

end
end CriticalRange
