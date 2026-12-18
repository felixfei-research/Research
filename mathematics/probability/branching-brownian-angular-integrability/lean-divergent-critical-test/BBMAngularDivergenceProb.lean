import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open scoped ENNReal NNReal
open MeasureTheory Set Filter Topology
noncomputable section
namespace BBMAngular

theorem ae_infinite_of_late_levels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (I : Ω→ℝ≥0∞) (hI : Measurable I)
    (reach : ∀ N : ℕ, ∀ ε : ℝ≥0∞, 0<ε → 1-ε ≤ P {ω | (N:ℝ≥0∞)≤I ω}) :
    ∀ᵐ ω ∂P,I ω=⊤ := by
  have hM (N : ℕ) : MeasurableSet {ω | (N:ℝ≥0∞)≤I ω} :=
    measurableSet_le measurable_const hI
  have h1 (N : ℕ) : P {ω | (N:ℝ≥0∞)≤I ω}=1 := by
    apply le_antisymm prob_le_one
    by_contra! h
    have hε : 0<((1-P {ω | (N:ℝ≥0∞)≤I ω})/2) := by
      exact ENNReal.div_pos (tsub_pos_of_lt h).ne' (by norm_num)
    have hbound := reach N _ hε
    have hsum : P {ω | (N:ℝ≥0∞)≤I ω} + (1-P {ω | (N:ℝ≥0∞)≤I ω})=1 :=
      add_tsub_cancel_of_le prob_le_one
    have hP : P {ω | (N:ℝ≥0∞)≤I ω} < ⊤ := h.trans ENNReal.one_lt_top
    have hD : 1-P {ω | (N:ℝ≥0∞)≤I ω} < ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top)
    have hplus : P {ω | (N:ℝ≥0∞)≤I ω} + (1-P {ω | (N:ℝ≥0∞)≤I ω})/2 < 1 :=
      (ENNReal.add_lt_add_left hP.ne (ENNReal.half_lt_self (tsub_pos_of_lt h).ne' hD.ne)).trans_eq hsum
    exact (not_lt_of_ge (by simpa only [add_comm] using (tsub_le_iff_right.mp hbound))) hplus
  have ha (N : ℕ) : ∀ᵐ ω ∂P,(N:ℝ≥0∞) ≤ I ω := by
    rw [ae_iff]
    change P ({ω | (N:ℝ≥0∞)≤I ω}ᶜ)=0
    rw [measure_compl (hM N) (by simp [h1]),measure_univ,h1,tsub_self]
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  apply top_unique
  rw [←ENNReal.iSup_natCast]
  exact iSup_le hω

#print axioms ae_infinite_of_late_levels
end BBMAngular
