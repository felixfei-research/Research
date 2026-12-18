import CompactTreeArc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes
set_option maxHeartbeats 1000000

def Exceptional {X : Type*} [MetricSpace X] (R : ℝ→X→ℝ) (b : ℝ) : Prop :=
  0<b ∧ (∃ x,R b x=0) ∧ ¬HasZeroBall (R b)

theorem zero_iff_dense_small {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X→ℝ) (hf : Continuous f) (h0 : ∀ x,0≤f x) (d : ℕ→X) (hd : DenseRange d) :
    (∃ x,f x=0) ↔ ∀ n : ℕ,∃ j : ℕ,f (d j)<1/(n+1:ℝ) := by
  constructor
  · rintro ⟨x,hx⟩ n
    let U := {z | f z<1/(n+1:ℝ)}
    have hU : IsOpen U := isOpen_lt hf continuous_const
    have hxU : x∈U := by change f x < _; rw [hx]; positivity
    obtain ⟨z,hz,hzU⟩ := hd.inter_open_nonempty U hU ⟨x,hxU⟩
    obtain ⟨j,rfl⟩ := hzU
    exact ⟨j,hz⟩
  · intro h
    have hne : (univ : Set X).Nonempty := ⟨d 0,mem_univ _⟩
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn hne hf.continuousOn
    refine ⟨x,le_antisymm ?_ (h0 x)⟩
    by_contra! hx0
    have hlim : Tendsto (fun n : ℕ=>(1:ℝ)/(n+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hx0).exists
    obtain ⟨j,hj⟩ := h n
    have hh : f x≤f (d j) := hx (mem_univ (d j))
    linarith

theorem zero_ball_iff_basis {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (f : X→ℝ) (hf : Continuous f) (d : ℕ→X) (hd : DenseRange d) :
    HasZeroBall f ↔ ∃ V : TopologicalSpace.countableBasis X,∀ j : ℕ,d j∈(V:Set X) → f (d j)=0 := by
  constructor
  · rintro ⟨y,δ,hδ,hf0⟩
    have hy : y∈Metric.ball y δ := Metric.mem_ball_self hδ
    obtain ⟨V,hV,_,hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hy Metric.isOpen_ball
    exact ⟨⟨V,hV⟩,fun j hj=>hf0 _ (hsub hj)⟩
  · rintro ⟨V,hV⟩
    obtain ⟨y,hy⟩ := TopologicalSpace.nonempty_of_mem_countableBasis V.property
    have ho := TopologicalSpace.isOpen_of_mem_countableBasis V.property
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho y hy
    refine ⟨y,δ,hδ,fun x hx=>?_⟩
    by_contra hh
    let U := (V:Set X) ∩ {z | f z≠0}
    have hU : IsOpen U := ho.inter (isClosed_eq hf continuous_const).isOpen_compl
    have hxU : x∈U := ⟨hball hx,hh⟩
    obtain ⟨z,hz,hzU⟩ := hd.inter_open_nonempty U hU ⟨x,hxU⟩
    obtain ⟨j,rfl⟩ := hzU
    exact hz.2 (hV j hz.1)

theorem measurable_exceptional {Driver X : Type*} [MeasurableSpace Driver]
    [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
    (R : Driver→ℝ→X→ℝ)
    (hR : ∀ x,Measurable (fun wb : Driver×ℝ=>R wb.1 wb.2 x))
    (hCont : ∀ w b,0<b→Continuous (R w b)) (h0 : ∀ w b,0<b→∀ x,0≤R w b x) :
    MeasurableSet {wb : Driver×ℝ | Exceptional (R wb.1) wb.2} := by
  let d : ℕ→X := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  let Good₁ : Set (Driver×ℝ) := ⋂ n : ℕ,⋃ j : ℕ,{wb | R wb.1 wb.2 (d j)<1/(n+1:ℝ)}
  letI : Countable (TopologicalSpace.countableBasis X) :=
    (TopologicalSpace.countable_countableBasis X).to_subtype
  let Good₂ : Set (Driver×ℝ) := ⋃ V : TopologicalSpace.countableBasis X,
    ⋂ j : ℕ, {wb | d j∈(V:Set X) → R wb.1 wb.2 (d j)=0}
  have h₁ : MeasurableSet Good₁ := MeasurableSet.iInter fun n=>
    MeasurableSet.iUnion fun j=>measurableSet_lt (hR (d j)) measurable_const
  have h₂ : MeasurableSet Good₂ := MeasurableSet.iUnion fun V=>
    MeasurableSet.iInter fun j=>by
      by_cases h : d j∈(V:Set X)
      · simpa only [h,true_implies] using measurableSet_eq_fun (hR (d j)) measurable_const
      · simp [h]
  have hp : MeasurableSet {wb : Driver×ℝ | 0<wb.2} := measurableSet_lt measurable_const measurable_snd
  have he : {wb : Driver×ℝ | Exceptional (R wb.1) wb.2} =
      {wb : Driver×ℝ | 0<wb.2} ∩ Good₁ ∩ Good₂ᶜ := by
    ext wb
    by_cases hpos : 0<wb.2
    · unfold Exceptional Good₁ Good₂
      simp only [mem_setOf_eq,mem_inter_iff,hpos,true_and,mem_iInter,mem_iUnion,mem_compl_iff]
      rw [zero_iff_dense_small _ (hCont _ _ hpos) (h0 _ _ hpos) d hd,
        zero_ball_iff_basis _ (hCont _ _ hpos) d hd]
    · simp [Exceptional,hpos]
  rw [he]
  exact (hp.inter h₁).inter h₂.compl

theorem exceptional_null_under_independent_driver {Ω Driver X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Driver] [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : RootArcs X) (driver : Ω→Driver) (b : Ω→ℝ)
    (hDriver : Measurable driver) (hb : Measurable b)
    (R : Driver→ℝ→X→ℝ) (W : Driver→X→ℝ)
    (hR : ∀ x,Measurable (fun wb : Driver×ℝ=>R wb.1 wb.2 x))
    (hCommon : ∀ w,CommonDriver A (W w) (R w))
    (hInd : Measure.map (fun ω=>(driver ω,b ω)) P = (Measure.map driver P).prod (Measure.map b P))
    (hAtom : ∀ x>0,P {ω | b ω=x}=0) :
    ∀ᵐ ω ∂P,¬Exceptional (R (driver ω)) (b ω) := by
  letI : Nonempty X := ⟨A.root⟩
  let E : Set (Driver×ℝ) := {wb | Exceptional (R wb.1) wb.2}
  have hE : MeasurableSet E := measurable_exceptional R hR
    (fun w=>(hCommon w).continuous) (fun w=>(hCommon w).nonnegative)
  let Q := Measure.map b P
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hb.aemeasurable
  rw [ae_iff]
  push_neg
  change P ((fun ω=>(driver ω,b ω)) ⁻¹' E)=0
  rw [←Measure.map_apply (hDriver.prodMk hb) hE,hInd,Measure.prod_apply hE]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Eventually.of_forall fun w=>?_
  by_cases hh : (Prod.mk w ⁻¹' E).Nonempty
  · obtain ⟨x,hx⟩ := hh
    have hxp : 0<x := hx.1
    have hsub : Prod.mk w ⁻¹' E ⊆ {x} :=
      fun y hy=>graft_exception_unique A (W w) (R w) (hCommon w) hy hx
    exact measure_mono_null hsub (by
      change (Measure.map b P) {x}=0
      rw [Measure.map_apply hb (measurableSet_singleton x)]
      exact hAtom x hxp)
  · simp [not_nonempty_iff_eq_empty.mp hh]

#print axioms measurable_exceptional
#print axioms exceptional_null_under_independent_driver
end CompactTreeLocalTimes
