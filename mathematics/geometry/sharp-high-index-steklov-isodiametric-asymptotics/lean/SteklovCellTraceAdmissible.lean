import SteklovPhysicalCellForm
import SteklovCellIntegrability
import SteklovEuclideanCellBulk
import SteklovCellWeakAdmissible

/-!
The actual physical boundary mass and the actual cut/sheared energy, with
integrability proved from smoothness, finite real graph arclength and
the explicit chart.  No supplied trace/energy inequalities are inputs.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Interval

namespace SharpSteklov

theorem lipschitzOn_affine_side {I : Set ℝ} {a c : ℝ → ℝ} {Ka Kc : ℝ≥0}
    (ha : LipschitzOnWith Ka a I) (hc : LipschitzOnWith Kc c I) (v : ℝ) :
    LipschitzOnWith (Kc+Ka*‖v‖₊) (fun x => c x+a x*v) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist (c x+a x*v) (c y+a y*v) = |(c x-c y)+(a x-a y)*v| := by
      rw [Real.dist_eq]
      congr 1
      ring
    _ ≤ |c x-c y|+|(a x-a y)*v| := abs_add_le _ _
    _ ≤ (Kc : ℝ)*dist x y+((Ka : ℝ)*dist x y)*|v| := by
      rw [abs_mul]
      apply add_le_add
      · simpa only [Real.dist_eq] using hc.dist_le_mul x hx y hy
      · apply mul_le_mul_of_nonneg_right _ (abs_nonneg v)
        simpa only [Real.dist_eq] using ha.dist_le_mul x hx y hy
    _ = ((Kc+Ka*‖v‖₊ : ℝ≥0) : ℝ)*dist x y := by
      simp only [NNReal.coe_add,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
      ring

theorem physicalCellPush_side_square_integrable {l r v : ℝ} {a c : ℝ → ℝ}
    {Ka Kc : ℝ≥0} {u : PlanarTest} (ha : LipschitzOnWith Ka a (Icc l r))
    (hc : LipschitzOnWith Kc c (Icc l r)) (ha0 : ∀ x ∈ Icc l r, a x ≠ 0)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2)) :
    Integrable (fun z : Plane => (physicalCellPush l r a c u (euclideanX z) (euclideanY z))^2)
      ((Measure.hausdorffMeasure 1).restrict (euclideanGraph (fun x => c x+a x*v) '' Icc l r)) := by
  let f (x : ℝ) := c x+a x*v
  let S := euclideanGraph f '' Icc l r
  let μ := (Measure.hausdorffMeasure (X := Plane) 1).restrict S
  have hLip := lipschitzOn_affine_side ha hc v
  have hK : IsCompact S := isCompact_Icc.image_of_continuousOn (euclideanGraph_continuousOn hLip.continuousOn)
  have hFinite : Measure.hausdorffMeasure 1 S < ∞ :=
    euclideanGraph_measure_finite hLip (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  letI : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hFinite⟩
  have hC : Continuous (fun z : Plane => (u (euclideanX z) v)^2) :=
    (hu.comp (euclideanX_lipschitz.continuous.prodMk continuous_const)).pow 2
  have hInt : IntegrableOn (fun z : Plane => (u (euclideanX z) v)^2) S μ :=
    hC.continuousOn.integrableOn_compact hK
  have hInt' : Integrable (fun z : Plane => (u (euclideanX z) v)^2) μ := by
    simpa only [IntegrableOn,μ,Measure.restrict_restrict hK.measurableSet,inter_self] using hInt
  apply hInt'.congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  rcases hz with ⟨x,hx,rfl⟩
  simp only [euclideanX_euclideanGraph,euclideanY_euclideanGraph]
  exact congrArg (fun q : ℝ => q^2) (physicalCellPush_trace_eq a c u hx (ha0 x hx)).symm

theorem actual_physicalCellPush_trace_lower {l r h : ℝ} {a c : ℝ → ℝ} {Ka Kc : ℝ≥0}
    {u : PlanarTest} (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (ha0 : ∀ x ∈ Icc l r, a x ≠ 0) (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2)) :
    flatCellBoundaryTrace l r h u ≤ realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) := by
  apply physicalCellPush_real_boundary_trace_lower a c u ha0
  · intro y
    exact (lipschitzOn_affine_side ha hc y).continuousOn
  · intro y
    exact ((hu.comp (continuous_id.prodMk continuous_const)).pow 2).measurable
  · intro y
    exact physicalCellPush_side_square_integrable ha hc ha0 hu

theorem actual_physicalCellPush_form_negative
    {l r h η t : ℝ} {a c : ℝ → ℝ} {u : PlanarTest} {Ka Kc : ℝ≥0}
    (hlr : l ≤ r) (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ht : 0 < t)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (haPos : ∀ x ∈ Icc l r, 0 < a x)
    (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η))
    (hNeg : flatCellBulk l r h u - (t/(1+4*η))*flatCellBoundaryTrace l r h u < 0) :
    physicalCellBulk l r h a c (physicalCellPush l r a c u) -
      t * realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) < 0 := by
  have hA : 0 < 1+4*η := by linarith
  apply physicalCellPush_form_negative ht hA a c u _ _ hNeg
  · rw [physicalCellPush_bulk_eq_affine hlr]
    exact steklov_true_cell_bulk_comparison_smooth_probe hlr hh hη hsmall ha hc hu hNear
  · exact actual_physicalCellPush_trace_lower ha hc (fun x hx => (haPos x hx).ne') hu.continuous

/-- Literal Euclidean weak-H¹ and strict Rayleigh negativity of the actual
transported cell probe.  The physical bulk form is the volume integral of
its genuine weak-gradient energy; the boundary mass is on the two actual
Euclidean graphs, not on the cuts and not in the product max metric.  The
shape input is the true geometric membership of the open chart cell. -/
theorem actual_euclidean_transported_cell_negative
    {S : Set Plane} (hS : IsCompact S) {D : Set Plane} (hD : IsOpen D) (hDS : D ⊆ S)
    {l r h η t : ℝ} {a c : ℝ → ℝ} {Ka Kc ε B Z : ℝ≥0}
    (hlr : l ≤ r) (hh : 0 < h) (hη : 0 ≤ η) (hsmall : η ≤ 1/2) (ht : 0 < t)
    (hε : 0 < (ε : ℝ)) (ha : LipschitzOnWith Ka a (Icc l r))
    (hc : LipschitzOnWith Kc c (Icc l r))
    (haLower : ∀ x ∈ Icc l r, (ε : ℝ) ≤ a x)
    (hcBound : ∀ x ∈ Icc l r, |c x| ≤ (B : ℝ)) (hZ : ∀ z ∈ S, |euclideanY z| ≤ (Z : ℝ))
    (hShape : ∀ p : ℝ × ℝ, euclideanCoordinates.symm p ∈ D ↔
      p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (a p.1*(-h)+c p.1) (a p.1*h+c p.1))
    {u : PlanarTest} (hu : ContDiff ℝ 1 (fun p : ℝ × ℝ => u p.1 p.2))
    (hEnd : ∀ y : ℝ, u l y = 0 ∧ u r y = 0)
    (hNear : ∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ a x ∧ a x ≤ 1+η ∧
      (∀ y ∈ Icc (-h) h, |deriv c x+deriv a x*y| ≤ η))
    (hNeg : flatCellBulk l r h u - (t/(1+4*η))*flatCellBoundaryTrace l r h u < 0) :
    let P := physicalCellPush l r a c u
    let v := euclideanTrial P
    EuclideanWeakH1 D v ∧ (∃ L : ℝ≥0, LipschitzOnWith L v S) ∧
      actualEuclideanWeakEnergy D v - t*realCellBoundaryTrace l r h a c P < 0 := by
  obtain ⟨L,hLip,hWeak⟩ := actual_physicalCellPush_weakH1 hS hD hDS hlr hε ha hc haLower
    hcBound hZ u hu hEnd
  have hPos (x : ℝ) (hx : x ∈ Icc l r) : 0 < a x := hε.trans_le (haLower x hx)
  refine ⟨hWeak,⟨L,hLip⟩,?_⟩
  have hBulk := euclidean_cell_bulk_fubini (a := a) (c := c)
    (u := physicalCellPush l r a c u) hD.measurableSet hlr hh.le hShape
    (fun x hx => (hPos x ⟨hx.1.le,hx.2.le⟩).le) hWeak
  change actualEuclideanWeakEnergy D (euclideanTrial (physicalCellPush l r a c u)) -
    t * realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) < 0
  rw [hBulk]
  exact actual_physicalCellPush_form_negative hlr hh hη hsmall ht ha hc hPos hu hNear hNeg

#print axioms actual_euclidean_transported_cell_negative

#print axioms actual_physicalCellPush_form_negative

end SharpSteklov
