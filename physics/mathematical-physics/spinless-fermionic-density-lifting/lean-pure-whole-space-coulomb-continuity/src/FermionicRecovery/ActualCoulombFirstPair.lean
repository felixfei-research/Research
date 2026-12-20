import FermionicRecovery.PhysicalOddCollisionCube
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Literal repulsive first-pair Coulomb form for whole-space spinless states
Use the already established odd relative cube estimate for the *actual* state.
Its quadratic near-diagonal mass estimate gives the inverse-distance form
through layer cake. No Hardy or Sobolev estimate is an input. The representative
has value zero at the pair diagonal, as for real total inversion in Lean.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators ENNReal
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir

variable {n : ℕ}

noncomputable def literalCoulombKernel (x : PhysicalPoint 2) : ℝ := ‖x‖⁻¹

theorem literalCoulombKernel_measurable : Measurable literalCoulombKernel :=
  continuous_norm.measurable.inv

theorem literalCoulombKernel_nonneg (x : PhysicalPoint 2) : 0 ≤ literalCoulombKernel x :=
  inv_nonneg.mpr (norm_nonneg _)

noncomputable def literalFirstCoulomb (X : PhysicalConfig 2 (n+1)) : ℝ :=
  literalCoulombKernel (X 0-X 1)

theorem literalFirstCoulomb_measurable : Measurable (literalFirstCoulomb (n := n)) :=
  literalCoulombKernel_measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))

private theorem actual_first_pair_radius_measurable :
    Measurable (fun X : PhysicalConfig 2 (n+1) => ‖X 0-X 1‖) :=
  continuous_norm.measurable.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))

private theorem first_pair_coordinate
    (X : PhysicalConfig 2 (n+1)) (i : Fin 3) :
    (flattenedPhysicalRelative 2 n X).1 i = X 0 i-X 1 i := by
  unfold flattenedPhysicalRelative
  rw [MeasurableEquiv.trans_apply,actualRelativeTensorChart_fst,physicalPairRelative_apply,
    relativePairCLE_apply]
  change (X 0-X 1) i = X 0 i-X 1 i
  rw [PiLp.sub_apply]

/-- The representative of inverse distance on the exact first-pair diagonal
does not affect any Lebesgue integral. -/
theorem literal_first_physical_collision_diagonal_null :
    ∀ᵐ X : PhysicalConfig 2 (n+1) ∂volume, X 0 ≠ X 1 := by
  let T := flattenedPhysicalRelative 2 n
  let μ := (volume : Measure (Fin 3 → ℝ))
  let ν := (volume : Measure (PhysicalAxis 2 n → ℝ))
  have hAxis : ∀ᵐ z ∂μ, z 0 ≠ (0:ℝ) := by
    change ∀ᵐ z ∂(volume : Measure (Fin 3 → ℝ)), z 0 ≠ (0:ℝ)
    rw [MeasureTheory.volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 0
  have hProd : ∀ᵐ z ∂μ.prod ν, z.1 0 ≠ (0:ℝ) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hAxis
  have hPhys : ∀ᵐ X ∂volume, (T X).1 0 ≠ (0:ℝ) :=
    (flattenedPhysicalRelative_preserving 2 n).quasiMeasurePreserving.ae hProd
  filter_upwards [hPhys] with X hX
  intro hEq
  apply hX
  change (flattenedPhysicalRelative 2 n X).1 0 = 0
  rw [first_pair_coordinate,hEq,sub_self]

private theorem first_pair_ball_subset_cube (s : ℝ) :
    {X : PhysicalConfig 2 (n+1) | ‖X 0-X 1‖ ≤ s} ⊆ physicalRelativeCube s := by
  intro X hX
  change (flattenedPhysicalRelative 2 n X) ∈ relativeTensorCube s
  rw [relativeTensorCube,mem_prod]
  refine ⟨?_,mem_univ _⟩
  rw [mem_univ_pi]
  intro i
  rw [mem_Icc,first_pair_coordinate]
  apply abs_le.mp
  calc
    _ = ‖(X 0-X 1) i‖ := by rw [PiLp.sub_apply,Real.norm_eq_abs]
    _ ≤ ‖X 0-X 1‖ := PiLp.norm_apply_le _ _
    _ ≤ s := hX

noncomputable def literalStateMassMeasure (ψ : PhysicalConfig 2 (n+1) → ℂ) :
    Measure (PhysicalConfig 2 (n+1)) :=
  volume.withDensity (fun X => ENNReal.ofReal (complexConfigurationProbability ψ X))

private theorem probability_nonneg
    (ψ : PhysicalConfig 2 (n+1) → ℂ) (X : PhysicalConfig 2 (n+1)) :
    0 ≤ complexConfigurationProbability ψ X :=
  Complex.normSq_nonneg _

theorem literalStateMassMeasure_apply
    (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (hP : Integrable (complexConfigurationProbability ψ) volume)
    {s : Set (PhysicalConfig 2 (n+1))} (hs : MeasurableSet s) :
    literalStateMassMeasure ψ s =
      ENNReal.ofReal (∫ X in s, complexConfigurationProbability ψ X) := by
  rw [literalStateMassMeasure,withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal hP.integrableOn
      (Eventually.of_forall (probability_nonneg ψ))]

theorem literal_first_pair_ball_state_mass_bound
    (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    {s : ℝ} (hs : 0 ≤ s) :
    literalStateMassMeasure ψ {X | ‖X 0-X 1‖ ≤ s} ≤
      ENNReal.ofReal ((3*(∫ X, literalRelativeKinetic q X))*s^2) := by
  obtain ⟨hK,hCube⟩ := literal_physical_odd_collision_cube_kinetic_bound ψ q hψ hP hA hq
  have hBall : MeasurableSet {X : PhysicalConfig 2 (n+1) | ‖X 0-X 1‖ ≤ s} :=
    measurableSet_le actual_first_pair_radius_measurable measurable_const
  rw [literalStateMassMeasure_apply ψ hP hBall]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ X in physicalRelativeCube s, complexConfigurationProbability ψ X :=
      setIntegral_mono_set hP.integrableOn (Eventually.of_forall (probability_nonneg ψ))
        (Eventually.of_forall (first_pair_ball_subset_cube s))
    _ ≤ (3:ℝ)*s^2 * ∫ X in physicalRelativeCube s, literalRelativeKinetic q X := by
      simpa using hCube s hs
    _ ≤ (3:ℝ)*s^2 * ∫ X, literalRelativeKinetic q X :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hK (Eventually.of_forall (literalRelativeKinetic_nonneg q)))
        (by positivity)
    _ = _ := by ring

private theorem first_pair_superlevel_sublevel {t : ℝ} (ht : 0 < t) :
    {X : PhysicalConfig 2 (n+1) | t < literalFirstCoulomb X} ⊆
      {X | ‖X 0-X 1‖ ≤ t⁻¹} := by
  intro X hX
  change t < ‖X 0-X 1‖⁻¹ at hX
  change ‖X 0-X 1‖ ≤ t⁻¹
  by_cases hz : ‖X 0-X 1‖ = 0
  · simp only [hz,inv_zero] at hX
    exact (not_lt_of_ge ht.le hX).elim
  · have hRad : 0 < ‖X 0-X 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hInv : (t⁻¹)⁻¹ < ‖X 0-X 1‖⁻¹ := by simpa only [inv_inv] using hX
    exact ((inv_lt_inv₀ (inv_pos.mpr ht) hRad).mp hInv).le

private theorem inverseSq_integral (A : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => A * t ^ (-2 : ℝ)) (Ioi τ) ∧
      (∫ t in Ioi τ, A * t ^ (-2 : ℝ)) = A / τ := by
  have hR := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hτ
  refine ⟨hR.const_mul A,?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hτ]
  norm_num [Real.rpow_neg_one,div_eq_mul_inv]

/-- This is an actual integrability and infinitesimal form bound; `ψ` is not
assumed normalized. The bound controls the singular inverse-distance term
at every positive cutoff height. -/
theorem literal_first_pair_coulomb_form
    (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun X => literalFirstCoulomb X * complexConfigurationProbability ψ X) volume ∧
    (∫ X, literalFirstCoulomb X * complexConfigurationProbability ψ X) ≤
      τ*(∫ X, complexConfigurationProbability ψ X) +
        (3*(∫ X, literalRelativeKinetic q X))/τ := by
  let ν := literalStateMassMeasure ψ
  let P := complexConfigurationProbability ψ
  let A := 3*(∫ X, literalRelativeKinetic q X)
  let B := ∫ X, P X
  let G (t : ℝ) := ν {X | t < literalFirstCoulomb X}
  have hB : 0 ≤ B := integral_nonneg (probability_nonneg ψ)
  have hA₀ : 0 ≤ A :=
    mul_nonneg (by norm_num) (integral_nonneg (literalRelativeKinetic_nonneg q))
  have hν : ν univ = ENNReal.ofReal B := by
    simpa only [ν,B,P,Measure.restrict_univ] using
      (literalStateMassMeasure_apply ψ hP MeasurableSet.univ)
  have hGsmall (t : ℝ) : G t ≤ ENNReal.ofReal B := by
    rw [← hν]
    exact measure_mono (subset_univ _)
  have hGlarge (t : ℝ) (ht : 0 < t) : G t ≤ ENNReal.ofReal (A * t ^ (-2 : ℝ)) := by
    calc
      G t ≤ ν {X | ‖X 0-X 1‖ ≤ t⁻¹} :=
        measure_mono (first_pair_superlevel_sublevel ht)
      _ ≤ ENNReal.ofReal (A * (t⁻¹)^2) :=
        literal_first_pair_ball_state_mass_bound ψ q hψ hP hA hq (inv_nonneg.mpr ht.le)
      _ = _ := by rw [Real.rpow_neg ht.le, Real.rpow_two, inv_pow]
  have hSmall : (∫⁻ t in Ioc 0 τ, G t ∂volume) ≤ ENNReal.ofReal (τ*B) := by
    calc
      _ ≤ ∫⁻ _ in Ioc 0 τ, ENNReal.ofReal B ∂volume :=
        lintegral_mono hGsmall
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
          Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul hτ.le,mul_comm]
  obtain ⟨hTail,hTailExact⟩ := inverseSq_integral A hτ
  have hTail₀ : 0 ≤ᵐ[volume.restrict (Ioi τ)] fun t : ℝ => A * t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hA₀ (Real.rpow_nonneg (hτ.trans ht).le _)
  have hLarge : (∫⁻ t in Ioi τ, G t ∂volume) ≤ ENNReal.ofReal (A/τ) := by
    calc
      _ ≤ ∫⁻ t in Ioi τ, ENNReal.ofReal (A * t ^ (-2 : ℝ)) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hGlarge t (hτ.trans ht)
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hTail hTail₀,hTailExact]
  have hLayer : (∫⁻ X, ENNReal.ofReal (literalFirstCoulomb X) ∂ν) =
      ∫⁻ t in Ioi (0:ℝ), G t ∂volume :=
    lintegral_eq_lintegral_meas_lt ν
      (Eventually.of_forall (fun X => literalCoulombKernel_nonneg (X 0-X 1)))
      literalFirstCoulomb_measurable.aemeasurable
  have hLayerBound : (∫⁻ X, ENNReal.ofReal (literalFirstCoulomb X) ∂ν) ≤
      ENNReal.ofReal (τ*B+A/τ) := by
    rw [hLayer,← Ioc_union_Ioi_eq_Ioi hτ.le,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      ENNReal.ofReal_add (mul_nonneg hτ.le hB) (div_nonneg hA₀ hτ.le)]
    exact add_le_add hSmall hLarge
  have hPM : Measurable P := Complex.continuous_normSq.measurable.comp hψ
  let H (X : PhysicalConfig 2 (n+1)) := literalFirstCoulomb X * P X
  have hH₀ : 0 ≤ᵐ[(volume : Measure (PhysicalConfig 2 (n+1)))] H :=
    Eventually.of_forall (fun X => mul_nonneg (literalCoulombKernel_nonneg (X 0-X 1))
      (probability_nonneg ψ X))
  have hWeighted : (∫⁻ X, ENNReal.ofReal (H X) ∂volume) =
      ∫⁻ X, ENNReal.ofReal (literalFirstCoulomb X) ∂ν := by
    rw [show ν = volume.withDensity (fun X => ENNReal.ofReal (P X)) from rfl,
      lintegral_withDensity_eq_lintegral_mul volume hPM.ennreal_ofReal
        literalFirstCoulomb_measurable.ennreal_ofReal]
    apply lintegral_congr
    intro X
    change ENNReal.ofReal (literalFirstCoulomb X * P X) =
      ENNReal.ofReal (P X) * ENNReal.ofReal (literalFirstCoulomb X)
    have hW : 0 ≤ literalFirstCoulomb X := literalCoulombKernel_nonneg (X 0-X 1)
    rw [ENNReal.ofReal_mul hW,mul_comm]
  have hEN : (∫⁻ X, ENNReal.ofReal (H X) ∂volume) ≤ ENNReal.ofReal (τ*B+A/τ) := by
    rw [hWeighted]
    exact hLayerBound
  have hHI : Integrable H volume :=
    ⟨(literalFirstCoulomb_measurable.mul hPM).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hH₀).mpr (hEN.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hHI, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hτ.le hB)
    (div_nonneg hA₀ hτ.le))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hHI hH₀]
  exact hEN

end FermionicRecovery
