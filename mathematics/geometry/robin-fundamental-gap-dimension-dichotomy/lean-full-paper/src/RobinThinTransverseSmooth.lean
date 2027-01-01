import RobinThinSliceTransverse
import RobinThinBulkReadout
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 1000000
theorem thin_smooth_slice_inequality (k : ℕ) {D ε β C B : ℝ} (hD : 0<D) (hε : 0<ε) (hβ : 0≤β)
    (hβB : ε*β≤B)
    (hForm : ∀ (D ε x : ℝ) (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (β : ℝ),
      0≤β→ε*β≤B→∀ u : H1 (thinSliceCentered k D ε x hD hε hx).region,
      ((β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2)*‖H1Mass _ u‖^2≤
        robinActualQ (thinSliceCentered k D ε x hD hε hx) β u)
    {f : Point (k+3)→ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    thinProjectedSliceReadout k D ε 0 (fun z=>thinPressurePotential k D ε β C (z 0)*f z^2) x≤
      (∑ i : Fin (k+2), thinProjectedSliceReadout k D ε 0 (fun z=>(bulkPartial i.succ f z)^2) x)+
        β*thinSliceSurfaceReadout k D ε hD hε (fun z=>f z^2) x := by
  by_cases hx : |x|<D/2
  · let K:=thinSliceCentered k D ε x hD hε hx
    let g:=fun y=>f (axialJoin (k+1) x y)
    have hg : ContDiff ℝ 1 g := axial_slice_smooth (k+1) hf x
    have H:=hForm D ε x hD hε hx β hβ hβB (H1SmoothValue K.region g hg)
    change ((β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2)*‖H1Mass K.region (H1SmoothValue K.region g hg)‖^2 ≤
      (∑ i : Fin (k+2),‖partialMap K.region.carrier i (H1SmoothValue K.region g hg).val‖^2)+β*‖H1Trace K (H1SmoothValue K.region g hg)‖^2 at H
    rw [smooth_H1_mass_norm_sq K.region hg,smooth_H1_trace_norm_sq K hg] at H
    simp_rw [smooth_H1_partial_norm_sq K.region hg] at H
    have hL : thinProjectedSliceReadout k D ε 0 (fun z=>thinPressurePotential k D ε β C (z 0)*f z^2) x =
        ((β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2)*(∫ y in K.region.carrier,g y^2) := by
      rw [thin_weighted_bulk_readout,thin_pressure_potential_inside k hD hx,thin_slice_readout_inside k hD hε hx]
      rfl
    rw [hL]
    have hS : thinSliceSurfaceReadout k D ε hD hε (fun z=>f z^2) x=∫ y,g y^2 ∂surfaceMeasure K := by
      rw [thinSliceSurfaceReadout,dif_pos hx]
      rfl
    rw [hS]
    have hG (i : Fin (k+2)) : thinProjectedSliceReadout k D ε 0 (fun z=>(bulkPartial i.succ f z)^2) x=
        ∫ y in K.region.carrier,(bulkPartial i g y)^2 := by
      rw [thin_slice_readout_inside k hD hε hx]
      apply integral_congr_ae
      filter_upwards with y
      rw [axial_slice_partial (k+1) hf x y i]
    simp_rw [hG]
    exact H
  · have hx' : x∉thinAxialInterval D:=hx
    simp [thinProjectedSliceReadout,indicator_of_notMem hx',thinSliceSurfaceReadout,dif_neg hx]
theorem thin_smooth_transverse_form (k : ℕ) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ (D ε β : ℝ) (hD : 0<D) (hε : 0<ε),
      0≤β→ε*β≤B→∀ (f : Point (k+3)→ℝ), ContDiff ℝ 1 f→
      (∫ z in (thinPhysicalRegion k D ε hD hε).carrier,thinPressurePotential k D ε β C (z 0)*f z^2)≤
        (∑ i : Fin (k+2),∫ z in (thinPhysicalRegion k D ε hD hε).carrier,(bulkPartial i.succ f z)^2)+
        β*(∫ z,f z^2 ∂surfaceMeasure (thinPhysicalCentered k D ε hD hε)) := by
  obtain ⟨B,C,hB,hC,hForm⟩:=thin_slice_uniform_form k
  refine ⟨B,C,hB,hC,?_⟩
  intro D ε β hD hε hβ hβB f hf
  let P:=thinPressurePotential k D ε β C
  have hP : Continuous (fun z : Point (k+3)=>P (z 0)*f z^2) :=
    ((thin_pressure_potential_continuous k hD ε β C).comp ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin (k+3))).continuous)).mul (hf.continuous.pow 2)
  have hG (i : Fin (k+2)) : Continuous (fun z=>(bulkPartial i.succ f z)^2) := (partial_continuous hf _).pow 2
  have hS := thin_slice_surface_readout_integrable k hD hε (hf.continuous.pow 2)
  have H := integral_mono_ae (thin_bulk_fubini k hD hε hP).1
    ((integrable_finset_sum _ (fun i _=>(thin_bulk_fubini k hD hε (hG i)).1)).add (hS.const_mul β))
    (ae_of_all _ (thin_smooth_slice_inequality k hD hε hβ hβB hForm hf))
  change (∫ x,thinProjectedSliceReadout k D ε 0 (fun z=>P (z 0)*f z^2) x)≤∫ x,(∑ i : Fin (k+2),thinProjectedSliceReadout k D ε 0 (fun z=>(bulkPartial i.succ f z)^2) x)+β*thinSliceSurfaceReadout k D ε hD hε (fun z=>f z^2) x at H
  rw [←(thin_bulk_fubini k hD hε hP).2,integral_add
    (integrable_finset_sum _ (fun i _=>(thin_bulk_fubini k hD hε (hG i)).1)) (hS.const_mul β),
    integral_finset_sum _ (fun i _=>(thin_bulk_fubini k hD hε (hG i)).1),integral_const_mul] at H
  simp_rw [←(thin_bulk_fubini k hD hε (hG _)).2] at H
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (thin_coarea_surface_lower k hD hε (hf.continuous.pow 2) (fun _=>sq_nonneg _)) hβ) _)
#print axioms thin_smooth_slice_inequality
#print axioms thin_smooth_transverse_form
end RobinFull
