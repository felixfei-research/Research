import SteklovAlignedCell
import SteklovConvexCellWitness
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
An actual convex strip cut along a normalized diameter. The thin-cell
coefficients are calculated from its own roof and floor at a reference
abscissa; the near-isometry inputs follow from the true concavity bounds.
No graph shape or flat-triangle comparison is supplied.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology NNReal

namespace SharpSteklov
namespace DiameterAlignedBody
variable (K : DiameterAlignedBody)

/-- Continuous representatives on the body's closed support cannot
differ only on its true boundary.  Thus a direction detected by its
physical trace cannot become zero in the standard a.e. H¹ quotient. -/
theorem continuous_body_eq_of_ae_interior {u v : Plane → ℝ}
    (hu : ContinuousOn u K.carrier) (hv : ContinuousOn v K.carrier)
    (h : u =ᵐ[(volume : Measure Plane).restrict (interior K.carrier)] v) :
    EqOn u v K.carrier := by
  have hInt := Measure.eqOn_open_of_ae_eq h isOpen_interior
    (hu.mono interior_subset) (hv.mono interior_subset)
  have hCl : closure (interior K.carrier) = K.carrier :=
    (K.convex.closure_interior_eq_closure_of_nonempty_interior K.solid).trans
      K.compact.isClosed.closure_eq
  exact hInt.of_subset_closure hu hv interior_subset hCl.symm.subset

private theorem chart_restriction_facts {ε H l r q δ η : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hxlr : Icc l r ⊆ Icc ε (1-ε)) (hq : q ∈ Icc ε (1-ε))
    (hWidth : ε*H ≤ K.width q) (hDist : ∀ x ∈ Icc l r, dist x q ≤ δ)
    (hF : LipschitzOnWith (Real.toNNReal (H/ε)) K.roof (Icc ε (1-ε)))
    (hG : LipschitzOnWith (Real.toNNReal (H/ε)) (fun x => -K.floor x) (Icc ε (1-ε)))
    (hEtaScale : 2*δ/ε^2 ≤ η) (hEtaSlope : 2*H/ε ≤ η) (hSmall : η ≤ 1/2) :
    ∃ Ka Kc : ℝ≥0, LipschitzOnWith Ka (K.cellScale q) (Icc l r) ∧
      LipschitzOnWith Kc K.cellCenter (Icc l r) ∧
      (∀ x ∈ Icc l r, 1/2 ≤ K.cellScale q x) ∧
      (∀ x ∈ Icc l r, |K.cellCenter x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Icc l r), 1-η ≤ K.cellScale q x ∧ K.cellScale q x ≤ 1+η ∧
        ∀ y ∈ Icc (-K.cellHalf q) (K.cellHalf q),
          |deriv K.cellCenter x+deriv (K.cellScale q) x*y| ≤ η) := by
  let M := Real.toNNReal (H/ε)
  have hG' : LipschitzOnWith M K.floor (Icc ε (1-ε)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_neg_neg] using hG.dist_le_mul x hx y hy
  have hW : LipschitzOnWith (M+M*‖(-1 : ℝ)‖₊) K.width (Icc ε (1-ε)) := by
    simpa only [width,mul_neg_one,sub_eq_add_neg] using lipschitzOn_affine_side hG' hF (-1)
  have hSum := lipschitzOn_affine_side hG' hF (1 : ℝ)
  have hu : LipschitzOnWith 0 (fun _ : ℝ => (0 : ℝ)) (Icc ε (1-ε)) :=
    (LipschitzWith.const _).lipschitzOnWith
  have ha : LipschitzOnWith ((M+M*‖(-1 : ℝ)‖₊)*‖(K.width q)⁻¹‖₊)
      (K.cellScale q) (Icc ε (1-ε)) := by
    simpa only [cellScale,div_eq_mul_inv,zero_add] using
      lipschitzOn_affine_side hW hu (K.width q)⁻¹
  have hc : LipschitzOnWith ((M+M*‖(1 : ℝ)‖₊)*‖((2:ℝ)⁻¹)‖₊)
      K.cellCenter (Icc ε (1-ε)) := by
    simpa only [cellCenter,div_eq_mul_inv,zero_add,mul_one] using
      lipschitzOn_affine_side hSum hu ((2:ℝ)⁻¹)
  have hBounds (x : ℝ) (hx : x ∈ Icc l r) :
      1-η ≤ K.cellScale q x ∧ K.cellScale q x ≤ 1+η := by
    have habs := (K.cellScale_close_to_one hε hH hδ hF hG (hxlr hx) hq hWidth (hDist x hx)).trans hEtaScale
    obtain ⟨hL,hR⟩ := abs_le.mp habs
    exact ⟨by linarith,by linarith⟩
  have hMid (x : ℝ) (hx : x ∈ Icc l r) : |K.cellCenter x| ≤ 1 := by
    have hi := hxlr hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hε.le.trans hi.1,by linarith [hi.2]⟩
    have hRoof : planeCart x (K.roof x) ∈ K.carrier := K.roof_mem hx'
    have hFloor : planeCart x (K.floor x) ∈ K.carrier := K.floor_mem hx'
    have hf := K.y_mem_unit hRoof
    have hg := K.y_mem_unit hFloor
    change K.roof x ∈ Icc (-1 : ℝ) 1 at hf
    change K.floor x ∈ Icc (-1 : ℝ) 1 at hg
    apply abs_le.mpr
    unfold cellCenter
    exact ⟨by linarith [hf.1,hg.1],by linarith [hf.2,hg.2]⟩
  refine ⟨_,_,ha.mono hxlr,hc.mono hxlr,fun x hx => ?_,hMid,?_⟩
  · linarith [(hBounds x hx).1]
  have hNot (b : ℝ) : ∀ᵐ x ∂volume.restrict (Icc l r), x ≠ b := by
    apply ae_iff.mpr
    have e : {x : ℝ | ¬ x ≠ b} = ({b} : Set ℝ) := by ext x; simp
    rw [e,Measure.restrict_apply (measurableSet_singleton b)]
    exact measure_mono_null inter_subset_left (measure_singleton b)
  have hDP := ae_diffAt_Icc_of_lipschitzOn (hF.mono hxlr)
  have hDG := ae_diffAt_Icc_of_lipschitzOn (hG'.mono hxlr)
  filter_upwards [hDP,hDG,ae_restrict_mem measurableSet_Icc,hNot ε,hNot (1-ε)]
    with x hdx hdy hx hxe hxE
  refine ⟨(hBounds x hx).1,(hBounds x hx).2,fun y hy => ?_⟩
  have hi := hxlr hx
  have ho : x ∈ Ioo ε (1-ε) := ⟨lt_of_le_of_ne hi.1 hxe.symm,lt_of_le_of_ne hi.2 hxE⟩
  have hs := K.cellChart_hasDerivAt_and_shear_bound hε hH.le hF hG ho
    ((mul_pos hε hH).trans_le hWidth) hdx hdy hy
  rw [hs.1.deriv,hs.2.1.deriv]
  exact hs.2.2.trans hEtaSlope

theorem actual_convex_trimmed_cell_D_count {ε l r q δ η t : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hSmall : η ≤ 1/2) (ht : 0 < t)
    (hlr : l < r) (hL : ε ≤ l) (hR : r ≤ 1-ε) (hq : q ∈ Icc ε (1-ε))
    (hDist : ∀ x ∈ Icc l r, dist x q ≤ δ) (hEtaScale : 2*δ/ε^2 ≤ η)
    (hThin : ∀ x ∈ Icc (0 : ℝ) 1, 2*K.width x/ε ≤ η) :
    ∃ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V ∧
      ((r-l)*(t/(1+4*η))/Real.pi*stripCountProfile ((t/(1+4*η))*K.cellHalf q)-2 ≤
        (Module.finrank ℝ V : ℝ)) ∧
      (∀ v ∈ V, EuclideanWeakH1 (interior K.carrier) v ∧
        (∃ L, LipschitzOnWith L v K.carrier) ∧
        IntegrableOn (fun z => (v z)^2) (frontier K.carrier) (Measure.hausdorffMeasure 1) ∧
        (∀ z : Plane, euclideanX z ∉ Ioo l r → v z = 0)) ∧
      (∀ v ∈ V, v ≠ 0 → K.actualSteklovProbeForm t v < 0) ∧
      (∀ v ∈ V, v ≠ 0 → ∃ z ∈ frontier K.carrier, euclideanX z ∈ Ioo l r ∧ v z ≠ 0) := by
  obtain ⟨q₀,hq₀,hH,_,hWidth,hF,hG⟩ := K.width_trimmed_positive_and_lip ε hε
  have hI : Icc l r ⊆ Icc ε (1-ε) := fun x hx => ⟨hL.trans hx.1,hx.2.trans hR⟩
  have hW := (mul_pos hε hH).trans_le (hWidth q hq)
  obtain ⟨Ka,Kc,ha,hc,hHalf,hC,hNear⟩ := K.chart_restriction_facts hε hH hδ
    hI hq (hWidth q hq) hDist hF hG hEtaScale (hThin q₀ hq₀) hSmall
  have hHq : 0 < K.cellHalf q := div_pos hW (by norm_num)
  exact K.actual_convex_cell_D_trial_count (hε.trans_le hL) hlr (by linarith) hHq hη hSmall ht
    ha hc hHalf hC (fun x _ => by simpa only [add_comm] using (K.cellScale_center_sides hW.ne' x).1)
    (fun x _ => by simpa only [add_comm] using (K.cellScale_center_sides hW.ne' x).2) hNear

#print axioms continuous_body_eq_of_ae_interior
#print axioms actual_convex_trimmed_cell_D_count

end DiameterAlignedBody
end SharpSteklov
