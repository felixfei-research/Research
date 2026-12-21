import SteklovAffineLipschitz
import SteklovGraphFinite

/-!
Actual physical cell form on the cut-and-sheared functions, with arclength
on the two real graphs and no boundary mass on the two artificial cuts.
This is the single-cell transfer; assembled convex patch counts are later.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology

namespace SharpSteklov

def physicalCellBulk (l r h : ℝ) (a c : ℝ → ℝ) (v : PlanarTest) : ℝ :=
  ∫ x in l..r, ∫ z in a x*(-h)+c x..a x*h+c x, probeEnergyDensity v x z

def flatCellBulk (l r h : ℝ) (u : PlanarTest) : ℝ :=
  ∫ x in l..r, flatCellVerticalEnergy u h x

def realCellSideTrace (l r y : ℝ) (a c : ℝ → ℝ) (v : PlanarTest) : ℝ :=
  ∫ z in euclideanGraph (fun x => c x+a x*y) '' Icc l r,
    (v (euclideanX z) (euclideanY z))^2 ∂Measure.hausdorffMeasure 1

def flatCellBoundaryTrace (l r h : ℝ) (u : PlanarTest) : ℝ :=
  (∫ x in Icc l r, (u x h)^2) + ∫ x in Icc l r, (u x (-h))^2

def realCellBoundaryTrace (l r h : ℝ) (a c : ℝ → ℝ) (v : PlanarTest) : ℝ :=
  realCellSideTrace l r h a c v + realCellSideTrace l r (-h) a c v

theorem physicalCellPush_bulk_eq_affine {l r h : ℝ} (hlr : l ≤ r)
    (a c : ℝ → ℝ) (u : PlanarTest) :
    physicalCellBulk l r h a c (physicalCellPush l r a c u) =
      ∫ x in l..r, physicalCellVerticalEnergy a c u h x := by
  unfold physicalCellBulk
  rw [intervalIntegral.integral_of_le hlr,intervalIntegral.integral_of_le hlr]
  apply integral_congr_ae
  have hNe : ∀ᵐ x ∂volume.restrict (Ioc l r), x ≠ r := by
    apply ae_iff.mpr
    have e : {x : ℝ | ¬ x ≠ r} = ({r} : Set ℝ) := by ext x; simp
    rw [e,Measure.restrict_apply (measurableSet_singleton r)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton r)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hNe] with x hx hxr
  apply intervalIntegral.integral_congr
  intro z _
  exact cutExtend_energy_inside ⟨hx.1,lt_of_le_of_ne hx.2 hxr⟩ z

theorem physicalCellPush_real_side_trace_lower {l r y : ℝ}
    (a c : ℝ → ℝ) (u : PlanarTest)
    (ha : ∀ x ∈ Icc l r, a x ≠ 0)
    (hf : ContinuousOn (fun x => c x+a x*y) (Icc l r))
    (hu : Measurable (fun x => (u x y)^2))
    (hInt : Integrable (fun z : Plane => (physicalCellPush l r a c u (euclideanX z) (euclideanY z))^2)
      ((Measure.hausdorffMeasure 1).restrict (euclideanGraph (fun x => c x+a x*y) '' Icc l r))) :
    (∫ x in Icc l r, (u x y)^2) ≤ realCellSideTrace l r y a c (physicalCellPush l r a c u) := by
  let f (x : ℝ) := c x+a x*y
  let ν := (Measure.hausdorffMeasure 1).restrict (euclideanGraph f '' Icc l r)
  have hEq : (fun z : Plane => (u (euclideanX z) y)^2) =ᵐ[ν]
      (fun z : Plane => (physicalCellPush l r a c u (euclideanX z) (euclideanY z))^2) := by
    filter_upwards [ae_restrict_mem (euclideanGraph_measurableSet_Icc hf)] with z hz
    rcases hz with ⟨x,hx,rfl⟩
    simp only [euclideanX_euclideanGraph,euclideanY_euclideanGraph]
    exact congrArg (fun w : ℝ => w^2) (physicalCellPush_trace_eq a c u hx (ha x hx)).symm
  have hInt0 : Integrable (fun z : Plane => (u (euclideanX z) y)^2) ν := hInt.congr hEq.symm
  calc
    _ ≤ ∫ z, (u (euclideanX z) y)^2 ∂ν :=
      steklov_actual_euclidean_graph_real_trace (Icc l r) f _ hu (fun _ => sq_nonneg _) hInt0
    _ = _ := integral_congr_ae hEq

theorem physicalCellPush_real_boundary_trace_lower {l r h : ℝ}
    (a c : ℝ → ℝ) (u : PlanarTest)
    (ha : ∀ x ∈ Icc l r, a x ≠ 0)
    (hf : ∀ y : ℝ, ContinuousOn (fun x => c x+a x*y) (Icc l r))
    (hu : ∀ y : ℝ, Measurable (fun x => (u x y)^2))
    (hInt : ∀ y : ℝ, Integrable (fun z : Plane => (physicalCellPush l r a c u (euclideanX z) (euclideanY z))^2)
      ((Measure.hausdorffMeasure 1).restrict (euclideanGraph (fun x => c x+a x*y) '' Icc l r))) :
    flatCellBoundaryTrace l r h u ≤ realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) :=
  add_le_add (physicalCellPush_real_side_trace_lower a c u ha (hf h) (hu h) (hInt h))
    (physicalCellPush_real_side_trace_lower a c u ha (hf (-h)) (hu (-h)) (hInt (-h)))

/-- The physical cut/shear preserves strict negativity at threshold t when
the flat threshold is t/A and the actual energy distortion is at most A. -/
theorem physicalCellPush_form_negative {l r h t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (a c : ℝ → ℝ) (u : PlanarTest)
    (hE : physicalCellBulk l r h a c (physicalCellPush l r a c u) ≤ A*flatCellBulk l r h u)
    (hB : flatCellBoundaryTrace l r h u ≤ realCellBoundaryTrace l r h a c (physicalCellPush l r a c u))
    (hNeg : flatCellBulk l r h u - (t/A)*flatCellBoundaryTrace l r h u < 0) :
    physicalCellBulk l r h a c (physicalCellPush l r a c u) -
      t * realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) < 0 := by
  refine (sub_le_sub hE (mul_le_mul_of_nonneg_left hB ht.le)).trans_lt ?_
  have e : A*(flatCellBulk l r h u-(t/A)*flatCellBoundaryTrace l r h u) =
      A*flatCellBulk l r h u-t*flatCellBoundaryTrace l r h u := by
    field_simp [hA.ne'] <;> ring
  rw [← e]
  exact mul_neg_of_pos_of_neg hA hNeg

#print axioms physicalCellPush_real_boundary_trace_lower
#print axioms physicalCellPush_form_negative

end SharpSteklov
