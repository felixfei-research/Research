import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

noncomputable def levelPotential {A : Type*} [EMetricSpace A] [MeasurableSpace A]
    (μ : Measure A) (β : ℝ) (x : A) :=
  ∫⁻ y, ((edist x y)^β)⁻¹ ∂μ

lemma potential_measure_of_ball {A : Type*} [EMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} {β : ℝ} {C R : ℝ≥0∞} {x : A}
    (hβ : 0<β) (hC : C≠⊤) (hR : R≠⊤) (hP : levelPotential μ β x≤C) :
    μ {y | edist x y≤R}≤C*R^β := by
  let D := {y : A | edist x y≤R}
  have hD : MeasurableSet D := measurableSet_le (continuous_const.edist continuous_id).measurable measurable_const
  let k : ℝ≥0∞ := R^β
  have hk : k≠⊤ := (ENNReal.rpow_lt_top_of_nonneg hβ.le hR).ne
  have hm : k⁻¹*μ D≤C := calc
    _ = ∫⁻ _ in D,k⁻¹ ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ y in D,((edist x y)^β)⁻¹ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hD] with y hy
      exact ENNReal.inv_le_inv.2 ((ENNReal.rpow_le_rpow_iff hβ).2 hy)
    _ ≤ levelPotential μ β x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := hP
  by_cases h0 : k=0
  · have hz : μ D=0 := by
      by_contra hn
      rw [h0,ENNReal.inv_zero,ENNReal.top_mul hn] at hm
      exact hC (top_le_iff.1 hm)
    rw [hz]
    exact zero_le _
  · calc
      _ = (k⁻¹*μ D)*k := by rw [mul_right_comm,ENNReal.inv_mul_cancel h0 hk,one_mul]
      _ ≤ _ := mul_le_mul_right' hm _

lemma potential_restricted_set_bound {A : Type*} [EMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} {β : ℝ} {C R : ℝ≥0∞} {E S : Set A}
    (hβ : 0<β) (hC : C≠⊤) (hR : R≠⊤) (hE : MeasurableSet E)
    (hD : EMetric.diam S≤R) (hP : ∀ x∈E,levelPotential μ β x≤C) :
    (μ.restrict E) S≤C*R^β := by
  rw [Measure.restrict_apply' hE]
  by_cases h : (S∩E).Nonempty
  · obtain ⟨x,hxS,hxE⟩ := h
    exact (measure_mono (show S∩E⊆{y | edist x y≤R} from fun y hy =>
      (EMetric.edist_le_diam_of_mem hxS hy.1).trans hD)).trans
        (potential_measure_of_ball hβ hC hR (hP x hxE))
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact zero_le _

theorem potential_positive_hausdorff_dimension {A : Type*} [EMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} {β : ℝ≥0} {C : ℝ≥0∞} {E F : Set A}
    (hβ : 0<β) (hC₀ : 0<C) (hC : C≠⊤) (hE : MeasurableSet E) (hEF : E⊆F)
    (hMass : 0<μ E) (hP : ∀ x∈E,levelPotential μ β x≤C) :
    (β:ℝ≥0∞)≤dimH F := by
  let ν : Measure A := C⁻¹ • μ.restrict E
  have h : ν≤μH[(β:ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ 1 (by norm_num)
    intro S hS
    have ht : EMetric.diam S≠⊤ := ne_top_of_le_ne_top (by norm_num) hS
    have hb := potential_restricted_set_bound (NNReal.coe_pos.2 hβ) hC ht hE
      (R:=EMetric.diam S) (S:=S) le_rfl hP
    have hc := mul_le_mul_left' hb C⁻¹
    rw [← mul_assoc,ENNReal.inv_mul_cancel hC₀.ne' hC,one_mul] at hc
    exact hc
  have hν : 0<ν F := by
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' hE,inter_eq_right.2 hEF]
    exact ENNReal.mul_pos (ENNReal.inv_pos.2 hC).ne' hMass.ne'
  exact le_dimH_of_hausdorffMeasure_ne_zero ((hν.trans_le (h F)).ne')

end BrownianSpan
