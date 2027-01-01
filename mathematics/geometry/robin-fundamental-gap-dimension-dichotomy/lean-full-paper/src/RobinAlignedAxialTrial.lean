import RobinAlignedGapFlatSequence
import RobinAlignedPhysicalFiberLower
import RobinNonorthogonalTrial
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
def alignedAxialFun (g : ℝ→ℝ) : Point 2→ℝ:=g∘euclideanX
theorem aligned_axial_smooth {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (alignedAxialFun g) :=
  hg.comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
theorem aligned_axial_partial {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) (z : Point 2) (i : Fin 2) :
    bulkPartial i (alignedAxialFun g) z = if i=0 then deriv g (euclideanX z) else 0 := by
  unfold bulkPartial alignedAxialFun
  have H:=(hg.differentiable (by norm_num) (euclideanX z)).hasFDerivAt.comp z
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt
  rw [H.fderiv]
  fin_cases i <;> simp [EuclideanSpace.proj,EuclideanSpace.single_apply,ContinuousLinearMap.comp_apply,
    show fderiv ℝ g (euclideanX z) 1=deriv g (euclideanX z) from rfl]
theorem aligned_axial_bulk_readout (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Continuous g) :
    (∫ z,g (euclideanX z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)=
      ∫ x in Ioo (0:ℝ) 1,K.width x*g x^2 := by
  have h : MemLp (alignedAxialFun g) 2 (BulkMeasure (alignedRobinRegion K).carrier) :=
    cont_memLp_bounded_region (alignedRobinRegion K).compactClosure subset_closure (alignedRobinRegion K).open_carrier.measurableSet
      (hg.comp euclideanX_lipschitz.continuous)
  change (∫ z,(alignedAxialFun g z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)=_
  rw [aligned_bulk_fubini K h.integrable_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change (∫ y in Ioo (K.floor x) (K.roof x),g x^2)=_
  rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le),smul_eq_mul]
  rfl
theorem aligned_axial_surface_readout (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Continuous g)
    (hZ : ∀ x∉Ioo (0:ℝ) 1,g x=0) :
    (∫ z,(alignedAxialFun g z)^2 ∂alignedSurface K)=
      (∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.roof x)^2)*g x^2)+
      ∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.floor x)^2)*g x^2 := by
  have hC : Continuous (alignedAxialFun g):=hg.comp euclideanX_lipschitz.continuous
  have hI:=(surface_cont_memLp (alignedRobinCentered K) hC).integrable_sq
  have H:=aligned_surface_coarea_local K (hC.measurable.pow_const 2) hI (fun z hz=>by simp [alignedAxialFun,hZ _ hz])
  simpa [alignedAxialFun,alignedRoofMap,alignedFloorMap] using H
theorem aligned_axial_smooth_Q (K : DiameterAlignedBody) (β : ℝ) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g)
    (hZ : ∀ x∉Ioo (0:ℝ) 1,g x=0) :
    robinActualQ (alignedRobinCentered K) β (H1SmoothValue (alignedRobinRegion K) (alignedAxialFun g) (aligned_axial_smooth hg))=
      (∫ x in Ioo (0:ℝ) 1,K.width x*(deriv g x)^2)+
      β*((∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.roof x)^2)*g x^2)+
      ∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.floor x)^2)*g x^2) := by
  unfold robinActualQ
  rw [Fin.sum_univ_two]
  have h0:=smooth_H1_partial_norm_sq (alignedRobinRegion K) (aligned_axial_smooth hg) (0:Fin 2)
  have h1:=smooth_H1_partial_norm_sq (alignedRobinRegion K) (aligned_axial_smooth hg) (1:Fin 2)
  change ‖partialMap (alignedRobinRegion K).carrier 0 (H1SmoothValue (alignedRobinRegion K) (alignedAxialFun g) (aligned_axial_smooth hg)).val‖^2+‖partialMap (alignedRobinRegion K).carrier 1 (H1SmoothValue (alignedRobinRegion K) (alignedAxialFun g) (aligned_axial_smooth hg)).val‖^2+_= _
  rw [h0,h1]
  have H:=smooth_H1_trace_norm_sq (alignedRobinCentered K) (aligned_axial_smooth hg)
  change ‖H1Trace (alignedRobinCentered K) (H1SmoothValue (alignedRobinRegion K) (alignedAxialFun g) (aligned_axial_smooth hg))‖^2=∫ z,(alignedAxialFun g z)^2 ∂alignedSurface K at H

  rw [H,aligned_axial_surface_readout K hg.continuous hZ]
  simp_rw [aligned_axial_partial hg]
  simp only [if_true,show (1:Fin 2)≠0 by decide,if_false,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero,add_zero]
  rw [aligned_axial_bulk_readout K (hg.continuous_deriv (by norm_num))]
#print axioms aligned_axial_smooth
#print axioms aligned_axial_partial
#print axioms aligned_axial_bulk_readout
#print axioms aligned_axial_surface_readout
#print axioms aligned_axial_smooth_Q
end RobinFull
