import RobinProjectedModeSmooth
import RobinAlignedEndpointH1
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem projected_mode_H1_identity (K:DiameterAlignedBody) {β:ℝ} (hβ:0≤β)
    (u:H1 (alignedRobinRegion K)) (g:ℝ→ℝ) (F G:Point 2→ℝ) (hF:Continuous F)
    (hV:∀ x∈Ioo (0:ℝ) 1,∀ y∈Icc (K.floor x) (K.roof x),F (planeCart x y)=g x*sliceShiftMode (K.floor x) (K.roof x) β y)
    (hG:∀ x∈Ioo (0:ℝ) 1,∀ y∈Ioo (K.floor x) (K.roof x),G (planeCart x y)=g x*deriv (sliceShiftMode (K.floor x) (K.roof x) β) y)
    (hGL:MemLp G 2 (BulkMeasure (alignedRobinRegion K).carrier))
    (hQL:MemLp (fun z=>alignedFiberGround K β (euclideanX z)*F z) 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    (∫ z,G z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      β*(∫ z,|alignedNy K z| *(F z*H1Trace (alignedRobinCentered K) u z) ∂alignedSurface K)=
      ∫ z,alignedFiberGround K β (euclideanX z)*F z*H1Mass (alignedRobinRegion K) u z ∂BulkMeasure (alignedRobinRegion K).carrier := by
  let J:=alignedRobinRegion K
  let σ:=alignedSurface K
  let P:=alignedRobinCentered K
  let T (z:Point 2):=|alignedNy K z| *F z
  have hT:MemLp T 2 σ:=by
    apply (surface_cont_memLp P hF).of_le (((continuous_abs.measurable.comp (aligned_Ny_measurable K)).mul hF.measurable).aestronglyMeasurable)
    filter_upwards [aligned_Ny_abs_le K] with z hz
    change ‖|alignedNy K z| *F z‖≤‖F z‖
    rw [Real.norm_eq_abs,abs_mul,abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hz
  obtain ⟨f,hf,hLim⟩:=H1_smooth_dense_sequence J u
  let v:=fun n=>H1SmoothValue J (f n) (hf n)
  let D:=(partialMap J.carrier (1:Fin 2)).comp (H1 J).subtypeL
  have hd:Tendsto (fun n=>D (v n)) atTop (𝓝 (D u)):=D.continuous.continuousAt.tendsto.comp hLim
  have hm:Tendsto (fun n=>H1Mass J (v n)) atTop (𝓝 (H1Mass J u)):=(H1Mass J).continuous.continuousAt.tendsto.comp hLim
  have ht:Tendsto (fun n=>H1Trace P (v n)) atTop (𝓝 (H1Trace P u)):=(H1Trace P).continuous.continuousAt.tendsto.comp hLim
  have H1:=((fixed_memLp_pair_continuous hGL).continuousAt.tendsto.comp hd).add
    (((fixed_memLp_pair_continuous hT).continuousAt.tendsto.comp ht).const_mul β)
  have H2:= (fixed_memLp_pair_continuous hQL).continuousAt.tendsto.comp hm
  have hEq (n:ℕ):
      (∫ z,G z*D (v n) z ∂BulkMeasure J.carrier)+β*(∫ z,T z*H1Trace P (v n) z ∂σ)=
        ∫ z,alignedFiberGround K β (euclideanX z)*F z*H1Mass J (v n) z ∂BulkMeasure J.carrier := by
    have e1:(∫ z,G z*D (v n) z ∂BulkMeasure J.carrier)=∫ z,G z*bulkPartial 1 (f n) z ∂BulkMeasure J.carrier := by
      apply integral_congr_ae
      filter_upwards [H1_smooth_partial_ae J (f n) (hf n) 1] with z hz
      rw [show D (v n) z=bulkPartial 1 (f n) z from hz]
    have e2:(∫ z,T z*H1Trace P (v n) z ∂σ)=∫ z,|alignedNy K z| *(F z*f n z) ∂σ:=by
      apply integral_congr_ae
      filter_upwards [H1_smooth_trace_ae P (f n) (hf n)] with z hz
      rw [show H1Trace P (v n) z=f n z from hz];unfold T;ring
    have e3:(∫ z,alignedFiberGround K β (euclideanX z)*F z*H1Mass J (v n) z ∂BulkMeasure J.carrier)=
        ∫ z,alignedFiberGround K β (euclideanX z)*F z*f n z ∂BulkMeasure J.carrier := by
      apply integral_congr_ae
      filter_upwards [H1_smooth_mass_ae J (f n) (hf n)] with z hz
      rw [show H1Mass J (v n) z=f n z from hz]
    have hD:MemLp (bulkPartial 1 (f n)) 2 (BulkMeasure J.carrier):=
      cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (partial_continuous (hf n) 1)
    have hFn:MemLp (f n) 2 (BulkMeasure J.carrier):=
      cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (hf n).continuous
    rw [e1,e2,e3]
    exact projected_mode_smooth_identity K hβ (f n) (hf n) g F G hF hV hG (hGL.integrable_mul hD) (hQL.integrable_mul hFn)
  have H:=tendsto_nhds_unique H1 (H2.congr fun n=>(hEq n).symm)
  change (∫ z,G z*D u z ∂BulkMeasure J.carrier)+β*(∫ z,T z*H1Trace P u z ∂σ)=_ at H
  rw [show (∫ z,T z*H1Trace P u z ∂σ)=∫ z,|alignedNy K z| *(F z*H1Trace P u z) ∂σ by
    apply integral_congr_ae;exact ae_of_all _ fun z=>by unfold T;ring] at H
  exact H
#print axioms projected_mode_H1_identity
end RobinFull
