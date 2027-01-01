import RobinAlignedEndpointIdentity
import RobinAlignedEndpointSurface
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem fixed_memLp_inner {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ}
    (hf : MemLp f 2 μ) (u : Lp ℝ 2 μ) : ⟪hf.toLp f,u⟫_ℝ=∫ z,f z*u z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]
  simp [RCLike.inner_apply,mul_comm]
theorem fixed_memLp_pair_continuous {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ}
    (hf : MemLp f 2 μ) : Continuous (fun u : Lp ℝ 2 μ=>∫ z,f z*u z ∂μ) := by
  simp_rw [←fixed_memLp_inner hf]
  exact continuous_const.inner continuous_id
theorem aligned_endpoint_H1_identity (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K))
    {g : ℝ→ℝ} (hg : Measurable g) {a C : ℝ} (ha : 0<a) (hC : 0≤C)
    (hb : ∀ x,|g x|≤C) (hs : ∀ x∉Icc a (1-a),g x=0) :
    (∫ z,alignedEndpointBulkCoeff K g z*H1Mass (alignedRobinRegion K) u z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      (∫ z,alignedEndpointDerivCoeff K g z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier)=
      ∫ z,(|alignedNy K z| *g (euclideanX z))*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K := by
  let J:=alignedRobinRegion K
  let μ:=BulkMeasure J.carrier
  let P:=alignedRobinCentered K
  let σ:=alignedSurface K
  have hA : MemLp (alignedEndpointBulkCoeff K g) 2 μ :=
    MemLp.of_bound (aligned_endpoint_bulk_measurable K hg).aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      exact aligned_endpoint_bulk_bound K ha hC hb hs hz)
  have hB : MemLp (alignedEndpointDerivCoeff K g) 2 μ :=
    MemLp.of_bound (aligned_endpoint_deriv_measurable K hg).aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      exact aligned_endpoint_deriv_bound K hb hz)
  have hS : MemLp (fun z=>|alignedNy K z| *g (euclideanX z)) 2 σ :=
    MemLp.of_bound (((continuous_abs.measurable.comp (aligned_Ny_measurable K)).mul (hg.comp euclideanX_lipschitz.continuous.measurable)).aestronglyMeasurable) C (by
      filter_upwards [aligned_Ny_abs_le K] with z hz
      rw [Real.norm_eq_abs,abs_mul,abs_abs]
      exact (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans (by simpa using hb (euclideanX z)))
  obtain ⟨f,hf,hLim⟩:=H1_smooth_dense_sequence J u
  let v:=fun n=>H1SmoothValue J (f n) (hf n)
  have hm : Tendsto (fun n=>H1Mass J (v n)) atTop (𝓝 (H1Mass J u)):=
    (H1Mass J).continuous.continuousAt.tendsto.comp hLim
  let D:=(partialMap J.carrier (1:Fin 2)).comp (H1 J).subtypeL
  have hd : Tendsto (fun n=>D (v n)) atTop (𝓝 (D u)):=D.continuous.continuousAt.tendsto.comp hLim
  have ht : Tendsto (fun n=>H1Trace P (v n)) atTop (𝓝 (H1Trace P u)):=
    (H1Trace P).continuous.continuousAt.tendsto.comp hLim
  have hL:=((fixed_memLp_pair_continuous hA).continuousAt.tendsto.comp hm).add
    ((fixed_memLp_pair_continuous hB).continuousAt.tendsto.comp hd)
  have hR:=(fixed_memLp_pair_continuous hS).continuousAt.tendsto.comp ht
  apply tendsto_nhds_unique hL
  apply hR.congr'
  apply Eventually.of_forall
  intro n
  have h1 : (∫ z,alignedEndpointBulkCoeff K g z*H1Mass J (v n) z ∂μ)=
      ∫ z,alignedEndpointBulkCoeff K g z*f n z ∂μ := by
    apply integral_congr_ae
    filter_upwards [H1_smooth_mass_ae J (f n) (hf n)] with z hz
    rw [show H1Mass J (v n) z=f n z from hz]
  have h2 : (∫ z,alignedEndpointDerivCoeff K g z*D (v n) z ∂μ)=
      ∫ z,alignedEndpointDerivCoeff K g z*bulkPartial 1 (f n) z ∂μ := by
    apply integral_congr_ae
    filter_upwards [H1_smooth_partial_ae J (f n) (hf n) 1] with z hz
    rw [show D (v n) z=bulkPartial 1 (f n) z from hz]
  have h3 : (∫ z,(|alignedNy K z| *g (euclideanX z))*H1Trace P (v n) z ∂σ)=
      ∫ z,|alignedNy K z| *(g (euclideanX z)*f n z) ∂σ := by
    apply integral_congr_ae
    filter_upwards [H1_smooth_trace_ae P (f n) (hf n)] with z hz
    rw [show H1Trace P (v n) z=f n z from hz];ring
  simp only [Function.comp_apply]
  rw [h3,h1,h2,aligned_endpoint_smooth_identity K (hf n) hg ha hC hb hs]
  have hF : Integrable (f n) σ:= (surface_cont_memLp P (hf n).continuous : MemLp (f n) 2 σ).integrable (by norm_num)
  have hI : Integrable (fun z=>g (euclideanX z)*f n z) σ:=hF.bdd_mul' (hg.comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun z=>hb _)
  have hmF : Measurable (fun z=>g (euclideanX z)*f n z):=(hg.comp euclideanX_lipschitz.continuous.measurable).mul (hf n).continuous.measurable
  rw [aligned_projected_surface_readout K hmF hI]
  simp only [alignedRoofMap,alignedFloorMap,planeCart_x,mul_add]
  rw [integral_add]
  · exact (hI.mono_measure (show alignedRoofProjected K≤σ by rw [←aligned_pos_normal_eq_roof]; exact aligned_pos_density_le K)).comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  · exact (hI.mono_measure (show alignedFloorProjected K≤σ by rw [←aligned_neg_normal_eq_floor]; exact aligned_neg_density_le K)).comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
#print axioms fixed_memLp_inner
#print axioms fixed_memLp_pair_continuous
#print axioms aligned_endpoint_H1_identity
end RobinFull
