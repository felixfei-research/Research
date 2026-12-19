import LondonShiftedCut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace LondonUniform
noncomputable section

theorem cutEvent_measurable (x y : ℝ) : MeasurableSet (cutEvent x y) :=
  measurableSet_Ico.inter ((measurableSet_eq_fun_of_countable
    (Int.measurable_floor.comp (measurable_const.add measurable_id))
    (Int.measurable_floor.comp (measurable_const.add measurable_id))).compl)

theorem exists_shift_bounded_weighted_loss {J : Type*} [DecidableEq J]
    (S : Finset J) (w x y : J → ℝ) (hw : ∀ j∈S,0 ≤ w j) :
    ∃ t∈Ico (0:ℝ) 1,
      (∑ j∈S, if ⌊x j+t⌋≠⌊y j+t⌋ then w j else 0) ≤ ∑ j∈S,w j*|x j-y j| := by
  let m : Measure ℝ := volume.restrict (Ico 0 1)
  have h1 : m univ = 1 := by rw [Measure.restrict_apply_univ,Real.volume_Ico]; norm_num
  letI : IsProbabilityMeasure m := ⟨h1⟩
  let q (j : J) : ℝ → ℝ := (cutEvent (x j) (y j)).indicator (fun _ => w j)
  let c (t : ℝ) := ∑ j∈S,q j t
  let C := ∑ j∈S,w j*|x j-y j|
  have hqI (j : J) : Integrable (q j) m :=
    (integrable_const _).indicator (cutEvent_measurable (x j) (y j))
  have hCI : Integrable c m := integrable_finset_sum _ fun j _ => hqI j
  have hMass (j : J) : m (cutEvent (x j) (y j)) ≤ ENNReal.ofReal |x j-y j| :=
    ((Measure.restrict_le_self : m ≤ volume) _).trans (shifted_floor_cut_measure _ _)
  have hExpect : ∫ t,c t ∂m ≤ C := by
    unfold c C
    rw [integral_finset_sum _ (fun j _ => hqI j)]
    apply sum_le_sum
    intro j hj
    unfold q
    rw [integral_indicator_const _ (cutEvent_measurable _ _),smul_eq_mul,mul_comm]
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass j)
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at he
    exact mul_le_mul_of_nonneg_left he (hw j hj)
  have hc t (ht : t∈Ico (0:ℝ) 1) :
      c t = ∑ j∈S, if ⌊x j+t⌋≠⌊y j+t⌋ then w j else 0 := by
    apply sum_congr rfl
    intro j _
    simp [q,Set.indicator,cutEvent,ht.1,ht.2]
  by_contra hnot
  have hAll : ∀ t∈Ico (0:ℝ) 1,C<c t := fun t ht =>
    lt_of_not_ge (fun h => hnot ⟨t,ht,(hc t ht).symm ▸ h⟩)
  have hAE : ∀ᵐ t ∂m, 0 < c t-C := by
    filter_upwards [ae_restrict_mem measurableSet_Ico (μ := (volume : Measure ℝ))] with t ht
    exact sub_pos.2 (hAll t ht)
  have hSupp : m (Function.support (fun t => c t-C)) ≠ 0 := by
    have hh : ∀ᵐ t ∂m,t∈Function.support (fun t=>c t-C) := hAE.mono fun _ h => h.ne'
    have he : Function.support (fun t=>c t-C) =ᵐ[m] (Set.univ : Set ℝ) :=
      hh.mono fun t ht => propext (show t∈Function.support (fun t=>c t-C) ↔ t∈(Set.univ : Set ℝ) from iff_of_true ht (Set.mem_univ _))
    rw [measure_congr he,h1]
    norm_num
  have hI := (integral_pos_iff_support_of_nonneg_ae (hAE.mono fun _ h=>h.le)
    (hCI.sub (integrable_const C))).2 (pos_iff_ne_zero.2 hSupp)
  rw [integral_sub hCI (integrable_const C),integral_const,measureReal_univ_eq_one,one_smul] at hI
  linarith

#print axioms exists_shift_bounded_weighted_loss
end
end LondonUniform
