import SteklovDiameterBoundary
import SteklovCellTraceAdmissible
import SteklovEuclideanCellBulk

/-!
The trimmed triangular-chart calculation is against the body itself.
We identify its actual open cell, recover the full Euclidean bulk energy
since the two artificial cuts are Lebesgue-null, and recover the full
physical boundary mass of a cut-supported probe from precisely its two
true boundary graphs. No boundary condition is imposed on those graphs.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Interval NNReal

namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

def openVerticalCell (l r : ℝ) : Set Plane :=
  interior K.carrier ∩ euclideanX ⁻¹' Ioo l r

theorem open_openVerticalCell (l r : ℝ) : IsOpen (K.openVerticalCell l r) :=
  isOpen_interior.inter (isOpen_Ioo.preimage euclideanX_lipschitz.continuous)

theorem euclideanCoordinates_symm_eq_planeCart (p : ℝ × ℝ) :
    euclideanCoordinates.symm p = planeCart p.1 p.2 := by
  have hx := euclideanCoordinates_fst (euclideanCoordinates.symm p)
  have hy := euclideanCoordinates_snd (euclideanCoordinates.symm p)
  rw [MeasurableEquiv.apply_symm_apply] at hx hy
  rw [← planeCart_reconstruct (euclideanCoordinates.symm p),← hx,← hy]

theorem planeCart_interior_vertical_iff {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    planeCart x y ∈ interior K.carrier ↔ y ∈ Ioo (K.floor x) (K.roof x) := by
  constructor
  · intro h
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
    have hyK : planeCart x y ∈ K.carrier := interior_subset h
    have hy : y ∈ K.verticalSection x := hyK
    rw [K.verticalSection_eq_Icc hx'] at hy
    refine ⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩
    · intro e
      rw [← e] at h
      have he := K.floor_mem_actual_frontier hx'
      exact he.2 h
    · intro e
      rw [e] at h
      have he := K.roof_mem_actual_frontier hx'
      exact he.2 h
  · exact K.planeCart_mem_interior_of_between hx

theorem actual_openVerticalCell_shape {l r h : ℝ} {a c : ℝ → ℝ}
    (hl : 0 < l) (hr : r < 1)
    (hTop : ∀ x ∈ Icc l r, a x*h+c x = K.roof x)
    (hBot : ∀ x ∈ Icc l r, a x*(-h)+c x = K.floor x)
    (p : ℝ × ℝ) :
    euclideanCoordinates.symm p ∈ K.openVerticalCell l r ↔
      p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (a p.1*(-h)+c p.1) (a p.1*h+c p.1) := by
  rw [euclideanCoordinates_symm_eq_planeCart]
  change (planeCart p.1 p.2 ∈ interior K.carrier ∧ p.1 ∈ Ioo l r) ↔ _
  rw [and_comm]
  refine and_congr_right ?_
  intro hx
  have hx' : p.1 ∈ Icc l r := ⟨hx.1.le,hx.2.le⟩
  rw [hTop p.1 hx',hBot p.1 hx']
  exact K.planeCart_interior_vertical_iff ⟨hl.trans hx.1,hx.2.trans hr⟩

theorem euclidean_ae_not_vertical (d : ℝ) :
    ∀ᵐ p ∂(volume : Measure Plane), euclideanX p ≠ d := by
  have hR : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ d := by
    apply ae_iff.mpr
    have he : {x : ℝ | ¬ x ≠ d} = ({d} : Set ℝ) := by ext x; simp
    rw [he,measure_singleton]
  have hp : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ d :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).ae hR
  simpa only [euclideanCoordinates_fst] using
    euclideanCoordinates_volumePreserving.quasiMeasurePreserving.ae hp

theorem cut_physical_bulk_no_exposed_walls {l r : ℝ} (a c : ℝ → ℝ) (u : PlanarTest) :
    actualEuclideanWeakEnergy (interior K.carrier) (euclideanTrial (physicalCellPush l r a c u)) =
      actualEuclideanWeakEnergy (K.openVerticalCell l r) (euclideanTrial (physicalCellPush l r a c u)) := by
  let f := physicalCellPush l r a c u
  let G (z : Plane) :=
    (lineDeriv ℝ (euclideanTrial f) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
    (lineDeriv ℝ (euclideanTrial f) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2
  let W : Set Plane := euclideanX ⁻¹' Ioo l r
  have hW : MeasurableSet W := euclideanX_lipschitz.continuous.measurable measurableSet_Ioo
  change (∫ z in interior K.carrier, G z) = ∫ z in interior K.carrier ∩ W, G z
  rw [inter_comm (interior K.carrier), ← Measure.restrict_restrict hW, ← integral_indicator hW]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (euclidean_ae_not_vertical l),
    ae_restrict_of_ae (euclidean_ae_not_vertical r)] with z hL hR
  by_cases hz : z ∈ W
  · rw [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    dsimp only [G]
    rw [euclideanTrial_dx,euclideanTrial_dy]
    have hX : euclideanX z ∉ Icc l r := fun hI =>
      hz ⟨lt_of_le_of_ne hI.1 hL.symm,lt_of_le_of_ne hI.2 hR⟩
    change probeEnergyDensity (cutExtendTest l r (affineVerticalTest a c u))
      (euclideanX z) (euclideanY z) = 0
    exact cutExtend_energy_outside hX _

def actualBodyBoundaryMass (u : Plane → ℝ) : ℝ :=
  ∫ z in frontier K.carrier, (u z)^2 ∂Measure.hausdorffMeasure 1

theorem cut_physical_boundary_eq_two_graphs {l r h : ℝ} {a c : ℝ → ℝ}
    {Ka Kc : ℝ≥0} {u : PlanarTest} (hl : 0 < l) (hr : r < 1) (hh : 0 < h)
    (ha : LipschitzOnWith Ka a (Icc l r)) (hc : LipschitzOnWith Kc c (Icc l r))
    (hPos : ∀ x ∈ Icc l r, 0 < a x) (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hTop : ∀ x ∈ Icc l r, a x*h+c x = K.roof x)
    (hBot : ∀ x ∈ Icc l r, a x*(-h)+c x = K.floor x) :
    IntegrableOn (fun z : Plane => (euclideanTrial (physicalCellPush l r a c u) z)^2)
      (frontier K.carrier) (Measure.hausdorffMeasure 1) ∧
    K.actualBodyBoundaryMass (euclideanTrial (physicalCellPush l r a c u)) =
      realCellBoundaryTrace l r h a c (physicalCellPush l r a c u) := by
  let f (z : Plane) := (euclideanTrial (physicalCellPush l r a c u) z)^2
  let Γ : Measure Plane := Measure.hausdorffMeasure 1
  let U := euclideanGraph (fun x => c x+a x*h) '' Icc l r
  let V := euclideanGraph (fun x => c x+a x*(-h)) '' Icc l r
  have hVU : Disjoint U V := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have e := congrArg euclideanX (hxz.trans hyz.symm)
    simp only [euclideanX_euclideanGraph] at e
    subst y
    have e' := congrArg euclideanY (hxz.trans hyz.symm)
    simp only [euclideanY_euclideanGraph] at e'
    nlinarith [mul_pos (hPos x hx) hh]
  have hU : MeasurableSet U := euclideanGraph_measurableSet_Icc (lipschitzOn_affine_side ha hc h).continuousOn
  have hV : MeasurableSet V := euclideanGraph_measurableSet_Icc (lipschitzOn_affine_side ha hc (-h)).continuousOn
  have hBC (x : ℝ) (hx : x ∈ Icc l r) : x ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_le hx.1,hx.2.trans_lt hr⟩
  have hUF : U ⊆ frontier K.carrier := by
    rintro z ⟨x,hx,rfl⟩
    change planeCart x (c x+a x*h) ∈ _
    rw [add_comm (c x),hTop x hx]
    have hi := hBC x hx
    exact K.roof_mem_actual_frontier ⟨hi.1.le,hi.2.le⟩
  have hVF : V ⊆ frontier K.carrier := by
    rintro z ⟨x,hx,rfl⟩
    change planeCart x (c x+a x*(-h)) ∈ _
    rw [add_comm (c x),hBot x hx]
    have hi := hBC x hx
    exact K.floor_mem_actual_frontier ⟨hi.1.le,hi.2.le⟩
  have hZero (z : Plane) (hz : z ∈ frontier K.carrier \ (U ∪ V)) : f z = 0 := by
    have hX : euclideanX z ∉ Icc l r := by
      intro hI
      apply hz.2
      have hz' := hz.1
      rw [← planeCart_reconstruct z] at hz'
      rcases (K.actual_frontier_vertical_iff (hBC _ hI)).1 hz' with he|he
      · left
        refine ⟨euclideanX z,hI,?_⟩
        change planeCart (euclideanX z) (c (euclideanX z)+a (euclideanX z)*h) = z
        rw [add_comm (c (euclideanX z)),hTop _ hI,← he,planeCart_reconstruct]
      · right
        refine ⟨euclideanX z,hI,?_⟩
        change planeCart (euclideanX z) (c (euclideanX z)+a (euclideanX z)*(-h)) = z
        rw [add_comm (c (euclideanX z)),hBot _ hI,← he,planeCart_reconstruct]
    simp only [f,euclideanTrial,physicalCellPush_vanishes_outside a c u hX,zero_pow (by norm_num : (2:ℕ)≠0)]
  have hIu : IntegrableOn f U Γ :=
    physicalCellPush_side_square_integrable ha hc (fun x hx => (hPos x hx).ne') hu
  have hIv : IntegrableOn f V Γ :=
    physicalCellPush_side_square_integrable ha hc (fun x hx => (hPos x hx).ne') hu
  have hMeas : MeasurableSet (frontier K.carrier \ (U ∪ V)) :=
    isClosed_frontier.measurableSet.diff (hU.union hV)
  have hAe : f =ᵐ[Γ.restrict (frontier K.carrier \ (U ∪ V))] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hMeas] with z hz using hZero z hz
  have hIz : IntegrableOn f (frontier K.carrier \ (U ∪ V)) Γ :=
    (integrable_zero Plane ℝ (Γ.restrict (frontier K.carrier \ (U ∪ V)))).congr hAe.symm
  have hDecomp : (frontier K.carrier \ (U ∪ V)) ∪ (U ∪ V) = frontier K.carrier :=
    diff_union_of_subset (union_subset hUF hVF)
  refine ⟨by rw [← hDecomp]; exact hIz.union (hIu.union hIv),?_⟩
  change (∫ z in frontier K.carrier, f z ∂Γ) = (∫ z in U, f z ∂Γ)+(∫ z in V, f z ∂Γ)
  rw [← hDecomp,setIntegral_union disjoint_sdiff_self_left (hU.union hV) hIz (hIu.union hIv),
    setIntegral_union hVU hV hIu hIv,integral_congr_ae hAe,integral_zero,zero_add]

#print axioms actual_openVerticalCell_shape
#print axioms cut_physical_bulk_no_exposed_walls
#print axioms cut_physical_boundary_eq_two_graphs

end DiameterAlignedBody
end SharpSteklov
