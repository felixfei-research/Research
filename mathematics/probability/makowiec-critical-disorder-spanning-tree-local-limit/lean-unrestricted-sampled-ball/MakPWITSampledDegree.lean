import MakSampledTailScale
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]

/-- A capped count is a bounded finite-window test. Monotone removal of
the cap and the cost cutoff proves actual finite degree at the limit root.
The assumption is on the limit of measurable finite bounded tests only. -/
theorem limiting_marked_degree_bound
    (μ : Measure Ω) (m : Ω→E→Prop) (label : Ω→E→ℝ)
    (hm : ∀ e,MeasurableSet {ω | m ω e}) (hX : ∀ e,Measurable (fun ω => label ω e))
    (K : ℝ≥0∞)
    (hClip : ∀ (R M : ℕ), (∫⁻ ω,min (M:ℝ≥0∞)
      (∑' e,if m ω e ∧ label ω e≤R then 1 else 0) ∂μ)≤K) :
    (∫⁻ ω,∑' e,if m ω e then 1 else 0 ∂μ)≤K := by
  classical
  let d (R : ℕ) (ω : Ω) := ∑' e, if m ω e ∧ label ω e≤R then (1:ℝ≥0∞) else 0
  have hDm (R : ℕ) : Measurable (d R) :=
    Measurable.ennreal_tsum fun e => Measurable.ite ((hm e).inter (measurableSet_le (hX e) measurable_const))
      measurable_const measurable_const
  have hd (ω : Ω) : (∑' e,if m ω e then (1:ℝ≥0∞) else 0)=⨆ R, d R ω := by
    apply le_antisymm
    · rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro A
      have hA : ∃ R : ℕ,∀ e∈A,label ω e≤R := by
        induction A using Finset.induction_on with
        | empty => exact ⟨0,by simp⟩
        | @insert e A he ih =>
          obtain ⟨R,hR⟩ := ih
          obtain ⟨L,hL⟩ := exists_nat_ge (label ω e)
          refine ⟨max L R,?_⟩
          intro f hf
          rcases mem_insert.mp hf with rfl|hf
          · exact hL.trans (Nat.cast_le.mpr (le_max_left _ _))
          · exact (hR f hf).trans (Nat.cast_le.mpr (le_max_right _ _))
      obtain ⟨R,hR⟩ := hA
      apply le_trans _ (le_iSup (fun R => d R ω) R)
      calc
        _ = ∑ e∈A, if m ω e ∧ label ω e≤R then (1:ℝ≥0∞) else 0 := by
          apply sum_congr rfl
          intro e he
          simp [hR e he]
        _ ≤ _ := ENNReal.sum_le_tsum _
    · apply iSup_le
      intro R
      apply ENNReal.tsum_le_tsum
      intro e
      by_cases he : m ω e <;> by_cases hr : label ω e≤R <;> simp [he,hr]
  have hMono : Monotone d := by
    intro a b hab ω
    apply ENNReal.tsum_le_tsum
    intro e
    change (if m ω e ∧ label ω e≤a then (1:ℝ≥0∞) else 0) ≤ (if m ω e ∧ label ω e≤b then 1 else 0)
    by_cases he : m ω e ∧ label ω e≤a
    · rw [if_pos he,if_pos ⟨he.1,he.2.trans (Nat.cast_le.mpr hab)⟩]
    · rw [if_neg he]; exact zero_le _
  simp_rw [hd]
  rw [lintegral_iSup hDm hMono]
  apply iSup_le
  intro R
  have he (ω : Ω) : d R ω = ⨆ M : ℕ,min (M:ℝ≥0∞) (d R ω) := by
    change d R ω = ⨆ M : ℕ, (M:ℝ≥0∞) ⊓ d R ω
    rw [←iSup_inf_eq,ENNReal.iSup_natCast,top_inf_eq]
  rw [show (fun ω => d R ω) = (fun ω => ⨆ M : ℕ,min (M:ℝ≥0∞) (d R ω)) from funext he]
  rw [lintegral_iSup (fun M => measurable_const.min (hDm R)) (fun a b hab ω => min_le_min_right _ (Nat.cast_le.mpr hab))]
  exact iSup_le fun M => hClip R M

theorem finite_actual_incident_marks_ae
    (μ : Measure Ω) (m : Ω→E→Prop)
    (hm : ∀ e,MeasurableSet {ω | m ω e})
    (h : (∫⁻ ω,∑' e,if m ω e then (1:ℝ≥0∞) else 0 ∂μ)≠∞) :
    ∀ᵐ ω ∂μ, {e | m ω e}.Finite := by
  classical
  have hh := ae_lt_top (Measurable.ennreal_tsum fun e =>
    Measurable.ite (hm e) (measurable_const (a:=(1:ℝ≥0∞))) measurable_const) h
  filter_upwards [hh] with ω hω
  have hf := ENNReal.finite_const_le_of_tsum_ne_top hω.ne (one_ne_zero : (1:ℝ≥0∞)≠0)
  convert hf using 1
  ext e
  by_cases he : m ω e <;> simp [he]

theorem finite_marks_root_tail_probability
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : Ω→E→Prop) (label : Ω→E→ℝ)
    (hm : ∀ e,MeasurableSet {ω | m ω e}) (hX : ∀ e,Measurable (fun ω => label ω e))
    (hf : ∀ᵐ ω ∂μ,{e | m ω e}.Finite) :
    Tendsto (fun R : ℕ => μ {ω | ∃ e,m ω e ∧ (R:ℝ)<label ω e}) atTop (𝓝 0) := by
  classical
  let U (R : ℕ) : Set Ω := {ω | ∃ e,m ω e ∧ (R:ℝ)<label ω e}
  have hU (R : ℕ) : MeasurableSet (U R) := by
    have he : U R = ⋃ e : E, {ω | m ω e} ∩ {ω | (R:ℝ)<label ω e} := by ext ω; simp [U]
    rw [he]
    exact MeasurableSet.iUnion fun e => (hm e).inter (measurableSet_lt measurable_const (hX e))
  have ha : Antitone U := by
    intro a b hab ω hω
    obtain ⟨e,he,h⟩ := hω
    exact ⟨e,he,(Nat.cast_le.mpr hab).trans_lt h⟩
  have h0 : μ (⋂ R,U R)=0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf] with ω hω
    let A := hω.toFinset
    have hA : ∃ R : ℕ,∀ e∈A,label ω e≤R := by
      induction A using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert e A he ih =>
        obtain ⟨R,hR⟩ := ih
        obtain ⟨L,hL⟩ := exists_nat_ge (label ω e)
        refine ⟨max L R,?_⟩
        intro f hf'
        rcases mem_insert.mp hf' with rfl|hf'
        · exact hL.trans (Nat.cast_le.mpr (le_max_left _ _))
        · exact (hR f hf').trans (Nat.cast_le.mpr (le_max_right _ _))
    obtain ⟨R,hR⟩ := hA
    intro h
    obtain ⟨e,he,hE⟩ := mem_iInter.mp h R
    exact (not_lt_of_ge (hR e (hω.mem_toFinset.mpr he))) hE
  have hh := tendsto_measure_iInter_atTop (μ := μ) (s := U) (fun R => (hU R).nullMeasurableSet) ha
    ⟨0,measure_ne_top μ (U 0)⟩
  simpa only [Function.comp_def,h0,U] using hh
end MakWindow
