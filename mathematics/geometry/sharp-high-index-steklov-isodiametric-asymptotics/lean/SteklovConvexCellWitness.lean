import SteklovConvexCellMeasure
import SteklovShiftedFlatWitness

/-!
Actual single-cell Steklov test on a normalized convex body.  The
transported range is a finite-dimensional genuine test space on the
body: weak H¹ in the Euclidean interior, continuous actual boundary
values, real physical Dirichlet energy minus the Steklov mass, true
nonzero trace values, and an explicit count lower bound.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology NNReal

namespace SharpSteklov

namespace DiameterAlignedBody
variable (K : DiameterAlignedBody)

def actualSteklovProbeForm (t : ℝ) (u : Plane → ℝ) : ℝ :=
  actualEuclideanWeakEnergy (interior K.carrier) u - t*K.actualBodyBoundaryMass u

theorem actual_transported_cell_negative {l r h η t : ℝ} {a c : ℝ → ℝ} {Ka Kc : ℝ≥0}
    {u : PlanarTest} (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ht : 0 < t)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haHalf : ∀ x ∈ Icc l r, 1/2 ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ 1)
    (hTop : ∀ x ∈ Icc l r, a x*h+c x = K.roof x)
    (hBot : ∀ x ∈ Icc l r, a x*(-h)+c x = K.floor x)
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hEnd : ∀ y : ℝ, u l y = 0 ∧ u r y = 0)
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η))
    (hNeg : flatCellBulk l r h u - (t/(1+4*η))*flatCellBoundaryTrace l r h u < 0) :
    let v := euclideanTrial (physicalCellPush l r a c u)
    EuclideanWeakH1 (interior K.carrier) v ∧
      (∃ L, LipschitzOnWith L v K.carrier) ∧ K.actualSteklovProbeForm t v < 0 := by
  have hD : K.openVerticalCell l r ⊆ K.carrier := inter_subset_left.trans interior_subset
  have hPos (x : ℝ) (hx : x ∈ Icc l r) : 0 < a x := (by norm_num : (0:ℝ) < 1/2).trans_le (haHalf x hx)
  have hY (z : Plane) (hz : z ∈ K.carrier) : |euclideanY z| ≤ ((1 : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_one] using abs_le.mpr (K.y_mem_unit hz)
  obtain ⟨_,⟨L,hL⟩,hNegLocal⟩ :=
    actual_euclidean_transported_cell_negative (D := K.openVerticalCell l r)
      (ε := 1/2) (B := 1) (Z := 1) K.compact (K.open_openVerticalCell l r) hD
      hlr.le hh hη hsmall ht (by norm_num) ha hc
      (fun x hx => by exact_mod_cast haHalf x hx)
      (fun x hx => by simpa only [NNReal.coe_one] using hcBound x hx) hY
      (K.actual_openVerticalCell_shape hl hr hTop hBot) hu hEnd hNear hNeg
  refine ⟨actual_euclidean_weakH1_of_compact_Lipschitz K.compact isOpen_interior interior_subset hL,
    ⟨L,hL⟩,?_⟩
  unfold actualSteklovProbeForm
  rw [K.cut_physical_bulk_no_exposed_walls,
    (K.cut_physical_boundary_eq_two_graphs hl hr hh ha hc hPos hu.continuous hTop hBot).2]
  exact hNegLocal

theorem actual_convex_cell_D_trial_count {l r h η t : ℝ} {a c : ℝ → ℝ} {Ka Kc : ℝ≥0}
    (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ht : 0 < t)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haHalf : ∀ x ∈ Icc l r, 1/2 ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ 1)
    (hTop : ∀ x ∈ Icc l r, a x*h+c x = K.roof x)
    (hBot : ∀ x ∈ Icc l r, a x*(-h)+c x = K.floor x)
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η)) :
    ∃ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V ∧
      ((r-l)*(t/(1+4*η))/Real.pi*stripCountProfile ((t/(1+4*η))*h)-2 ≤
        (Module.finrank ℝ V : ℝ)) ∧
      (∀ v ∈ V, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L, LipschitzOnWith L v K.carrier) ∧
        IntegrableOn (fun z => (v z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1) ∧
        (∀ z : Plane, euclideanX z ∉ Ioo l r → v z = 0)) ∧
      (∀ v ∈ V, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ V, v ≠ 0 → ∃ z ∈ frontier K.carrier, euclideanX z ∈ Ioo l r ∧ v z ≠ 0) := by
  have hA : 0 < 1+4*η := by linarith
  obtain ⟨W,hFin,hCnt,hSmooth,hNeg,hTrace⟩ :=
    actual_shifted_rectangular_D_count hlr hh (div_pos ht hA)
  letI : FiniteDimensional ℝ W := hFin
  let F := (physicalEuclideanTrialLinear l r a c).comp W.subtype
  have hPos (x : ℝ) (hx : x ∈ Icc l r) : 0 < a x := (by norm_num : (0:ℝ) < 1/2).trans_le (haHalf x hx)
  have hY (z : Plane) (hz : z ∈ K.carrier) : |euclideanY z| ≤ ((1 : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_one] using abs_le.mpr (K.y_mem_unit hz)
  obtain ⟨hRank,hAdmissible⟩ :=
    actual_physical_cell_trial_space_weakH1 (D := interior K.carrier)
      (ε := 1/2) (B := 1) (Z := 1) K.compact isOpen_interior interior_subset
      hlr.le (by norm_num) ha hc
      (fun x hx => by exact_mod_cast haHalf x hx)
      (fun x hx => by simpa only [NNReal.coe_one] using hcBound x hx) hY W
      (fun u hu => ⟨(hSmooth u hu).1.of_le (by norm_num),(hSmooth u hu).2⟩) hTrace
  refine ⟨LinearMap.range F,inferInstance,?_,?_,?_,?_⟩
  · exact hCnt.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) hRank.symm)
  · intro v hv
    have hWk := hAdmissible v hv
    rcases hv with ⟨u,rfl⟩
    obtain ⟨hs,hEnd⟩ := hSmooth u u.property
    refine ⟨hWk.1,hWk.2,
      (K.cut_physical_boundary_eq_two_graphs hl hr hh ha hc hPos hs.continuous hTop hBot).1,?_⟩
    intro z hz
    let x := euclideanX z
    let y := euclideanY z
    change physicalCellPush l r a c u x y = 0
    by_cases hx : x ∈ Icc l r
    · have hxEq : x = l ∨ x = r := by
        by_contra hn
        push_neg at hn
        exact hz ⟨lt_of_le_of_ne hx.1 hn.1.symm,lt_of_le_of_ne hx.2 hn.2⟩
      change cutExtend l r (affineVerticalTest a c u) (x,y) = _
      rw [cutExtend_inside _ hx]
      unfold affineVerticalTest
      rcases hxEq with e|e
      · rw [e]
        exact (hEnd _).1
      · rw [e]
        exact (hEnd _).2
    · exact physicalCellPush_vanishes_outside a c u hx
  · rintro v ⟨u,rfl⟩ hNon
    have hU : (u : PlanarTest) ≠ 0 := fun e => hNon (by rw [show u=0 from Subtype.ext e,map_zero])
    obtain ⟨hs,hEnd⟩ := hSmooth u u.property
    exact (K.actual_transported_cell_negative hl hlr hr hh hη hsmall ht ha hc haHalf hcBound
      hTop hBot (hs.of_le (by norm_num)) hEnd hNear (hNeg u u.property hU)).2.2
  · rintro v ⟨u,rfl⟩ hNon
    have hU : (u : PlanarTest) ≠ 0 := fun e => hNon (by rw [show u=0 from Subtype.ext e,map_zero])
    obtain ⟨x,hx,hTraceₓ⟩ := hTrace u u.property hU
    have hEnd := (hSmooth u u.property).2
    have hlx : x ≠ l := by
      rintro rfl
      exact hTraceₓ.elim (fun h0 => h0 (hEnd h).1) (fun h0 => h0 (hEnd (-h)).1)
    have hrx : x ≠ r := by
      rintro rfl
      exact hTraceₓ.elim (fun h0 => h0 (hEnd h).2) (fun h0 => h0 (hEnd (-h)).2)
    have hInside : x ∈ Ioo l r := ⟨lt_of_le_of_ne hx.1 hlx.symm,lt_of_le_of_ne hx.2 hrx⟩
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hl.le.trans hx.1,hx.2.trans hr.le⟩
    have hValue (y : ℝ) : F u (planeCart x (c x+a x*y)) = (u : PlanarTest) x y := by
      change physicalCellPush l r a c u (euclideanX (planeCart x (c x+a x*y)))
        (euclideanY (planeCart x (c x+a x*y))) = _
      rw [planeCart_x,planeCart_y,physicalCellPush_trace_eq a c u hx (hPos x hx).ne']
    rcases hTraceₓ with he|he
    · refine ⟨planeCart x (c x+a x*h),?_,hInside,?_⟩
      · rw [add_comm (c x),hTop x hx]
        exact K.roof_mem_actual_frontier hx'
      · intro e
        exact he ((hValue h).symm.trans e)
    · refine ⟨planeCart x (c x+a x*(-h)),?_,hInside,?_⟩
      · rw [add_comm (c x),hBot x hx]
        exact K.floor_mem_actual_frontier hx'
      · intro e
        exact he ((hValue (-h)).symm.trans e)

#print axioms actual_transported_cell_negative
#print axioms actual_convex_cell_D_trial_count

end DiameterAlignedBody
end SharpSteklov
