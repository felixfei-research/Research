import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes

/-- Exact point-process input needed from the Itô excursion law:
the first factorial moment on positive local-time label strips. -/
structure ExcursionLabelProcess (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (excursionMeasure : Measure E) where
  events : Ω→Set (ℝ×E)
  count : Ω→Set (ℝ×E)→ℝ≥0∞
  classes : ℕ→Set E
  classes_cover : ∀ e,∃ n,e∈classes n
  classes_measurable : ∀ n,MeasurableSet (classes n)
  classes_finite : ∀ n,excursionMeasure (classes n)<⊤
  measurable_count : ∀ u n,Measurable (fun ω=>count ω ({u}×ˢ classes n))
  first_moment : ∀ u>0,∀ n,
      (∫⁻ ω,count ω ({u}×ˢ classes n) ∂P)= volume ({u}:Set ℝ)*excursionMeasure (classes n)
  each_point_counted : ∀ ω u e n,(u,e)∈events ω → e∈classes n → 1≤count ω ({u}×ˢ classes n)

theorem positive_deterministic_label_absent {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E}
    (labels : ExcursionLabelProcess Ω E P ν) (u : ℝ) (hu : 0<u) :
    ∀ᵐ ω ∂P,∀ e,(u,e)∉labels.events ω := by
  have hzero (n : ℕ) : ∀ᵐ ω ∂P,labels.count ω ({u}×ˢ labels.classes n)=0 := by
    apply (lintegral_eq_zero_iff (labels.measurable_count u n)).1
    rw [labels.first_moment u hu n,measure_singleton,zero_mul]
  filter_upwards [ae_all_iff.mpr hzero] with ω hω
  intro e he
  obtain ⟨n,hn⟩ := labels.classes_cover e
  have hh := labels.each_point_counted ω u e n he hn
  rw [hω n] at hh
  simp at hh

/-- Exact shifted-stop trace conditions. The first-hit condition is required
only when the stop lands at the attachment point. -/
structure ShiftedExcursionTrace {Ω E X : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} (labels : ExcursionLabelProcess Ω E P ν) (a : X) where
  path : Ω→ℝ→X
  lt : Ω→ℝ→ℝ
  last : Ω→ℝ
  stop : Ω→ℝ
  measurable_stopped_lt : Measurable (fun ω=>lt ω (stop ω))
  trace_property : ∀ᵐ ω ∂P,
    (path ω (stop ω)=a → last ω<stop ω ∧
      ∀ t∈Ioo (last ω) (stop ω),path ω t≠a) ∧
    (∀ s t, s<t → (∀ r∈Ioo s t,path ω r≠a) → lt ω s=lt ω t) ∧
    (∀ t,path ω t≠a → 0<lt ω t → ∃ e,(lt ω t,e)∈labels.events ω)

theorem positive_stopped_label_atomless {Ω E X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E}
    {labels : ExcursionLabelProcess Ω E P ν} {a : X}
    (trace : ShiftedExcursionTrace labels a) (u : ℝ) (hu : 0<u) :
    P {ω | trace.lt ω (trace.stop ω)=u}=0 := by
  apply measure_zero_iff_ae_nmem.2
  filter_upwards [positive_deterministic_label_absent labels u hu,trace.trace_property] with ω hω hTrace
  intro hEq
  have hEq' : trace.lt ω (trace.stop ω)=u := hEq
  by_cases ha : trace.path ω (trace.stop ω)=a
  · obtain ⟨hLast,hOff⟩ := hTrace.1 ha
    let t := (trace.last ω+trace.stop ω)/2
    have ht1 : trace.last ω<t := by dsimp [t]; linarith
    have ht2 : t<trace.stop ω := by dsimp [t]; linarith
    have htLt : trace.lt ω t=u := by
      rw [←hEq']
      exact hTrace.2.1 t _ ht2 (fun r hr=>hOff r ⟨ht1.trans hr.1,hr.2⟩)
    obtain ⟨e,he⟩ := hTrace.2.2 t (hOff t ⟨ht1,ht2⟩) (htLt.symm ▸ hu)
    exact hω e (by rwa [htLt] at he)
  · obtain ⟨e,he⟩ := hTrace.2.2 (trace.stop ω) ha (hEq'.symm ▸ hu)
    exact hω e (by rwa [hEq'] at he)

theorem positive_attachment_root_atomless {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : Ω→ℝ) (hL : ∀ u>0,P {ω | L ω=u}=0)
    (b : Ω→ℝ) (hb : ∀ᵐ ω ∂P,b ω=Real.sqrt (L ω)) :
    ∀ u>0,P {ω | b ω=u}=0 := by
  intro u hu
  apply measure_mono_null_ae (t:= {ω | L ω=u^2}) ?_ (hL _ (by positivity))
  filter_upwards [hb] with ω heq hω
  have h0 : 0<L ω := Real.sqrt_pos.mp (by rwa [←heq,hω])
  have he : Real.sqrt (L ω)=u := heq.symm.trans hω
  change L ω=u^2
  rw [←he,Real.sq_sqrt h0.le]

#print axioms positive_stopped_label_atomless
#print axioms positive_attachment_root_atomless
end CompactTreeLocalTimes
