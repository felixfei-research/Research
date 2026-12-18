import CompactTreeExceptional
import CompactTreeExcursion

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes

structure GraftInTree (X : Type*) [MetricSpace X] (skeleton : Set X) where
  inside : Set X
  open_inside : IsOpen inside
  carrier : Set X
  compact_carrier : IsCompact carrier
  attachment : X
  attachment_on_skeleton : attachment∈skeleton
  carrier_eq : carrier=insert attachment inside

theorem GraftInTree.inside_subset_carrier {X : Type*} [MetricSpace X] {skeleton : Set X}
    (G : GraftInTree X skeleton) : G.inside⊆G.carrier := by
  rw [G.carrier_eq]
  exact subset_insert _ _

theorem GraftInTree.zero_ball_ambient {X : Type*} [MetricSpace X] {skeleton : Set X}
    (G : GraftInTree X skeleton) (R : G.carrier→ℝ) (L : X→ℝ)
    (hAttached : 0<L G.attachment) (hField : ∀ x : G.carrier,L x=R x^2) :
    HasZeroBall R → HasZeroBall L := by
  rintro ⟨x,δ,hδ,hBall⟩
  have hx0 : R x=0 := hBall x (Metric.mem_ball_self hδ)
  have hxA : (x:X)≠G.attachment := by
    intro h
    have hh := hField x
    rw [h,hx0,zero_pow (by norm_num : (2:ℕ)≠0)] at hh
    linarith
  have hxG : (x:X)∈G.inside := by
    have h : (x:X)∈insert G.attachment G.inside := G.carrier_eq.le x.property
    rw [mem_insert_iff] at h
    exact h.resolve_left hxA
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp G.open_inside x hxG
  refine ⟨x,min ε δ,lt_min hε hδ,fun y hy=>?_⟩
  have hyG : y∈G.inside := hsub ((Metric.ball_subset_ball (min_le_left _ _)) hy)
  let yy : G.carrier := ⟨y,G.inside_subset_carrier hyG⟩
  have hyδ : yy∈Metric.ball x δ := Metric.ball_subset_ball (min_le_right _ _) hy
  simpa [hBall yy hyδ] using hField yy

structure GraftFieldDescription {Ω X Driver E : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Driver] [MetricSpace X] {skeleton : Set X} (G : GraftInTree X skeleton)
    (P : Measure Ω) (L : Ω→X→ℝ) where
  arcs : RootArcs G.carrier
  root_is_attachment : (arcs.root:X)=G.attachment
  driver : Ω→Driver
  base : Ω→ℝ
  measurable_driver : Measurable driver
  measurable_base : Measurable base
  W : Driver→G.carrier→ℝ
  R : Driver→ℝ→G.carrier→ℝ
  measurable_field : ∀ x,Measurable (fun wb : Driver×ℝ=>R wb.1 wb.2 x)
  driver_equation : ∀ w,CommonDriver arcs (W w) (R w)
  independent : Measure.map (fun ω=>(driver ω,base ω)) P=
    (Measure.map driver P).prod (Measure.map base P)
  excursionLaw : Measure E
  labels : ExcursionLabelProcess Ω E P excursionLaw
  trace : ShiftedExcursionTrace labels G.attachment
  base_sqrt : ∀ᵐ ω ∂P,base ω=Real.sqrt (trace.lt ω (trace.stop ω))
  trace_matches : ∀ᵐ ω ∂P,trace.lt ω (trace.stop ω)=L ω G.attachment
  fields_match : ∀ᵐ ω ∂P,∀ x:G.carrier,L ω x=(R (driver ω) (base ω) x)^2

theorem a_s_skeleton_dichotomy {Ω X Driver E ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Driver] [MeasurableSpace E] [MetricSpace X] [SecondCountableTopology X]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω→X→ℝ) (skeleton : Set X)
    (G : ι→GraftInTree X skeleton)
    (hCover : ∀ x, x∉skeleton → ∃ i,x∈(G i).inside)
    (hPositive : ∀ᵐ ω ∂P,∀ x∈skeleton,0<L ω x)
    (desc : ∀ i,GraftFieldDescription (Driver:=Driver) (E:=E) (G i) P L) :
    ∀ᵐ ω ∂P,(∀ x,0<L ω x) ∨ HasZeroBall (L ω) := by
  have hi (i : ι) : ∀ᵐ ω ∂P, ¬Exceptional ((desc i).R ((desc i).driver ω)) ((desc i).base ω) := by
    haveI : CompactSpace (G i).carrier := isCompact_iff_compactSpace.mp (G i).compact_carrier
    let M := desc i
    exact exceptional_null_under_independent_driver P M.arcs M.driver M.base M.measurable_driver M.measurable_base
      M.R M.W M.measurable_field M.driver_equation M.independent
      (positive_attachment_root_atomless P (fun ω=>M.trace.lt ω (M.trace.stop ω))
        (positive_stopped_label_atomless M.trace) M.base M.base_sqrt)
  filter_upwards [hPositive,ae_all_iff.mpr hi, ae_all_iff.mpr fun i=>(desc i).base_sqrt,
    ae_all_iff.mpr fun i=>(desc i).trace_matches,ae_all_iff.mpr fun i=>(desc i).fields_match]
    with ω hPos hExc hSqrt hMatch hField
  by_cases hAll : ∀ x,0<L ω x
  · exact Or.inl hAll
  push_neg at hAll
  obtain ⟨x,hx⟩ := hAll
  have hNot : x∉skeleton := fun h=>not_lt_of_ge hx (hPos _ h)
  obtain ⟨i,hi⟩ := hCover x hNot
  let M := desc i
  let y : (G i).carrier := ⟨x,(G i).inside_subset_carrier hi⟩
  have hy : M.R (M.driver ω) (M.base ω) y=0 := by
    have hFld := hField i y
    change L ω x = (M.R (M.driver ω) (M.base ω) y)^2 at hFld
    nlinarith
  have ha : 0<L ω (G i).attachment := hPos _ (G i).attachment_on_skeleton
  have hb : 0<M.base ω := by
    have hh := hSqrt i
    change M.base ω=Real.sqrt (M.trace.lt ω (M.trace.stop ω)) at hh
    rw [hh,hMatch i]
    exact Real.sqrt_pos.2 ha
  have hZero : HasZeroBall (M.R (M.driver ω) (M.base ω)) := by
    by_contra h
    exact hExc i ⟨hb,⟨y,hy⟩,h⟩
  exact Or.inr ((G i).zero_ball_ambient _ _ ha (hField i) hZero)

#print axioms a_s_skeleton_dichotomy
end CompactTreeLocalTimes
