import FermionicReservoir.SmoothTensorBoxTests
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Locally integrable transverse tests separated by explicit smooth boxes

All boxes, the countable exhaustion and the signed density argument are
actual. This is a component of the multidimensional weak-axis argument,
not a supplied Sobolev result.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FermionicReservoir

variable {ι : Type*} [Fintype ι]

theorem ae_zero_of_integrable_rat_box_integrals (F : (ι → ℝ) → ℝ)
    (hFm : Measurable F) (hF : Integrable F volume)
    (hInt : ∀ a b : ι → ℚ,
      (∫ x in openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)), F x) = 0) :
    F =ᵐ[volume] 0 := by
  let μ := (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (F x))
  let ν := (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (-F x))
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hF.2
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hF.neg.2
  have hEq : μ = ν := by
    apply measure_ext_rat_boxes
    intro a b
    apply (ENNReal.toReal_eq_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
    apply sub_eq_zero.mp
    unfold μ ν
    rw [withDensity_apply _ (openBox_measurableSet _ _),
      withDensity_apply _ (openBox_measurableSet _ _)]
    rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.integrableOn]
    exact hInt a b
  have hMS : μ ⟂ₘ ν := withDensity_ofReal_mutuallySingular hFm
    (μ := (volume : Measure (ι → ℝ)))
  have hνzero : ν = 0 := by
    rw [hEq] at hMS
    exact (Measure.MutuallySingular.self_iff ν).mp hMS
  have hμzero : μ = 0 := hEq.trans hνzero
  have hpos : (fun x => ENNReal.ofReal (F x)) =ᵐ[volume] 0 :=
    (withDensity_eq_zero_iff hFm.ennreal_ofReal.aemeasurable).mp hμzero
  have hneg : (fun x => ENNReal.ofReal (-F x)) =ᵐ[volume] 0 :=
    (withDensity_eq_zero_iff hFm.neg.ennreal_ofReal.aemeasurable).mp hνzero
  filter_upwards [hpos, hneg] with t ht hu
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp ht)
    (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hu))

theorem ae_zero_of_locallyIntegrable_open_box_integrals (F : (ι → ℝ) → ℝ)
    (hFm : Measurable F) (hF : LocallyIntegrable F volume)
    (hInt : ∀ a b : ι → ℝ, (∫ x in openBox a b, F x) = 0) :
    F =ᵐ[volume] 0 := by
  let J (n : ℕ) := openBox (fun _ : ι => -((n : ℝ)+1)) (fun _ : ι => ((n : ℝ)+1))
  have hcut (n : ℕ) : (J n).indicator F =ᵐ[volume] 0 := by
    apply ae_zero_of_integrable_rat_box_integrals ((J n).indicator F)
      (hFm.indicator (openBox_measurableSet _ _))
    · exact (integrable_indicator_iff (openBox_measurableSet _ _)).2
        ((hF.integrableOn_isCompact (closedBox_isCompact _ _)).mono_set
          (openBox_subset_closedBox _ _))
    · intro a b
      rw [setIntegral_indicator (openBox_measurableSet _ _)]
      let a' (i : ι) := max (a i : ℝ) (-((n : ℝ)+1))
      let b' (i : ι) := min (b i : ℝ) ((n : ℝ)+1)
      have he : openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ∩ J n =
          openBox a' b' := by
        ext x
        simp only [J, a', b', openBox, mem_inter_iff, Set.mem_univ_pi, mem_Ioo,
          max_lt_iff, lt_min_iff]
        constructor
        · intro ⟨h₁, h₂⟩ i
          exact ⟨⟨(h₁ i).1, (h₂ i).1⟩, (h₁ i).2, (h₂ i).2⟩
        · intro h
          exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
      rw [he]
      exact hInt a' b'
  filter_upwards [ae_all_iff.mpr hcut] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ J N := by
    apply Set.mem_univ_pi.mpr
    intro i
    have hr : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact abs_lt.mp (by linarith)
  simpa only [indicator_of_mem hmem, Pi.zero_apply] using hx N

theorem ae_zero_of_locallyIntegrable_tensor_tests (F : (ι → ℝ) → ℝ)
    (hFm : Measurable F) (hF : LocallyIntegrable F volume)
    (hTest : ∀ (a b : ι → ℝ) (n : ℕ),
      (∫ x, smoothTensorBoxTest a b n x * F x) = 0) :
    F =ᵐ[volume] 0 :=
  ae_zero_of_locallyIntegrable_open_box_integrals F hFm hF
    (openBox_integral_eq_zero_of_tensor_tests F hF hTest)

end FermionicReservoir
