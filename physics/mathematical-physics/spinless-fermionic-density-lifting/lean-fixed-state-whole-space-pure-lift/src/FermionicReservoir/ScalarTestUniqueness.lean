import FermionicReservoir.SmoothBoxTests
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Scalar distribution uniqueness from actual smooth tests

Pass from smooth interval tests to interval integrals, then use the
uniqueness of finite positive Borel measures on rational open intervals.
Apply the finite argument on every bounded cutoff; no manifold, generic
distribution package, or assumed equality from a finite list of tests.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace FermionicReservoir

theorem ae_zero_of_integral_rat_interval_eq_zero (F : ℝ → ℝ) (hFm : Measurable F)
    (hF : Integrable F volume)
    (hInt : ∀ a b : ℚ, (∫ x in Ioo (a : ℝ) (b : ℝ), F x) = 0) :
    F =ᵐ[volume] 0 := by
  let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (F x))
  let ν := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (-F x))
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hF.2
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hF.neg.2
  have hEq : μ = ν := by
    apply Real.measure_ext_Ioo_rat
    intro a b
    apply (ENNReal.toReal_eq_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
    apply sub_eq_zero.mp
    unfold μ ν
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo]
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.integrableOn]
    exact hInt a b
  have hMS : μ ⟂ₘ ν := withDensity_ofReal_mutuallySingular hFm (μ := (volume : Measure ℝ))
  have hνzero : ν = 0 := by
    rw [hEq] at hMS
    exact (Measure.MutuallySingular.self_iff ν).mp hMS
  have hμzero : μ = 0 := hEq.trans hνzero
  have hpos : (fun x => ENNReal.ofReal (F x)) =ᵐ[volume] 0 :=
    (withDensity_eq_zero_iff (hFm.ennreal_ofReal.aemeasurable)).mp hμzero
  have hneg : (fun x => ENNReal.ofReal (-F x)) =ᵐ[volume] 0 :=
    (withDensity_eq_zero_iff (hFm.neg.ennreal_ofReal.aemeasurable)).mp hνzero
  filter_upwards [hpos, hneg] with t ht hu
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp ht)
    (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hu))

theorem ae_zero_of_locallyIntegrable_rat_interval_tests (F : ℝ → ℝ) (hFm : Measurable F)
    (hF : LocallyIntegrable F volume)
    (hInt : ∀ a b : ℚ, (∫ x in Ioo (a : ℝ) (b : ℝ), F x) = 0) :
    F =ᵐ[volume] 0 := by
  let J (n : ℕ) : Set ℝ := Ioo (-((n : ℝ)+1)) ((n : ℝ)+1)
  have hJn (n : ℕ) : MeasurableSet (J n) := measurableSet_Ioo
  have hcut (n : ℕ) : (J n).indicator F =ᵐ[volume] 0 := by
    apply ae_zero_of_integral_rat_interval_eq_zero ((J n).indicator F) (hFm.indicator (hJn n))
    · exact (integrable_indicator_iff (hJn n)).2
        ((hF.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    · intro a b
      rw [setIntegral_indicator (hJn n)]
      change (∫ x in Ioo (a : ℝ) (b : ℝ) ∩ Ioo (-((n : ℝ)+1)) ((n : ℝ)+1), F x) = 0
      rw [Ioo_inter_Ioo]
      change (∫ x in Ioo (max (a : ℝ) (-((n : ℝ)+1))) (min (b : ℝ) ((n : ℝ)+1)), F x) = 0
      simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_neg,
        Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
        hInt (max a (-((n : ℚ)+1))) (min b ((n : ℚ)+1))
  filter_upwards [ae_all_iff.mpr hcut] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  have hmem : x ∈ J N := by
    have hh : |x| < (N : ℝ) + 1 := by linarith
    exact abs_lt.mp hh
  simpa only [indicator_of_mem hmem, Pi.zero_apply] using hx N

theorem ae_zero_of_locallyIntegrable_open_interval_tests (F : ℝ → ℝ) (hFm : Measurable F)
    (hF : LocallyIntegrable F volume)
    (hInt : ∀ a b : ℝ, (∫ x in Ioo a b, F x) = 0) :
    F =ᵐ[volume] 0 :=
  ae_zero_of_locallyIntegrable_rat_interval_tests F hFm hF (fun a b => hInt a b)

theorem ae_zero_of_locallyIntegrable_scalar_smooth_tests (F : ℝ → ℝ) (hFm : Measurable F)
    (hF : LocallyIntegrable F volume)
    (hTest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * F x) = 0) :
    F =ᵐ[volume] 0 :=
  ae_zero_of_locallyIntegrable_open_interval_tests F hFm hF
    (interval_integral_eq_zero_of_smooth_tests F hF hTest)

end FermionicReservoir
