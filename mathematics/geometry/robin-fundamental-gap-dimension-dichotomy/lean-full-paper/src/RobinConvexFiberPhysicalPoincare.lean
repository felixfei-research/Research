import RobinConvexFiberSmoothPoincare
import RobinConvexFiberProjectionLp
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem convex_fiber_integrated_poincare (K : Region 2) {C : ℝ} (hC : 0<C)
    (hWidth : ∀ x,sSup (convexOpenFiber K x)-sInf (convexOpenFiber K x)≤C)
    {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    (Real.pi^2/C^2)*(∫ z,(convexFiberRemainder K f z)^2 ∂BulkMeasure K.carrier)≤
      ∫ z,(bulkPartial 1 f z)^2 ∂BulkMeasure K.carrier := by
  have hF:=cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous
  have hR:=(convex_fiber_remainder_memLp K hf.continuous.measurable hF).integrable_sq
  have hD:=(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf 1)).integrable_sq
  rw [←planar_zero_func_integral,←planar_zero_func_integral]
  change (Real.pi^2/C^2)*(∫ z,planarZeroFunc K (fun z=>(convexFiberRemainder K f z)^2) z ∂((volume:Measure ℝ).prod volume))≤
    ∫ z,planarZeroFunc K (fun z=>(bulkPartial 1 f z)^2) z ∂((volume:Measure ℝ).prod volume)
  rw [integral_prod _ (planar_zero_func_integrable K hR),integral_prod _ (planar_zero_func_integrable K hD),←integral_const_mul]
  apply integral_mono_ae ((planar_slice_integrable K hR).const_mul _) (planar_slice_integrable K hD)
  filter_upwards with x
  change (Real.pi^2/C^2)*planarSliceIntegral K (fun z=>(convexFiberRemainder K f z)^2) x≤
    planarSliceIntegral K (fun z=>(bulkPartial 1 f z)^2) x
  rw [convex_fiber_integral,convex_fiber_integral]
  exact convex_fiber_smooth_poincare K x hC (hWidth x) hf
theorem convex_fiber_PH1_poincare (K : Region 2) {C : ℝ} (hC : 0<C)
    (hWidth : ∀ x,sSup (convexOpenFiber K x)-sInf (convexOpenFiber K x)≤C)
    (u : H1 K) :
    (Real.pi^2/C^2)*‖convexRemainderLp K (H1Mass K u)‖^2≤‖partialMap K.carrier 1 u.val‖^2 := by
  obtain ⟨f,hf,hLim⟩:=H1_smooth_dense_sequence K u
  let v:=fun n=>H1SmoothValue K (f n) (hf n)
  have hm : Tendsto (fun n=>H1Mass K (v n)) atTop (𝓝 (H1Mass K u)):=
    (H1Mass K).continuous.continuousAt.tendsto.comp hLim
  have hR : Tendsto (fun n=>convexRemainderLp K (H1Mass K (v n))) atTop (𝓝 (convexRemainderLp K (H1Mass K u))):=
    (convex_remainderLp_lipschitz K).continuous.continuousAt.tendsto.comp hm
  let P := (partialMap K.carrier (1:Fin 2)).comp (H1 K).subtypeL
  have hP : Tendsto (fun n=>P (v n)) atTop (𝓝 (P u)):=P.continuous.continuousAt.tendsto.comp hLim
  apply le_of_tendsto_of_tendsto ((hR.norm.pow 2).const_mul (Real.pi^2/C^2)) (hP.norm.pow 2)
  apply Eventually.of_forall
  intro n
  have hF := cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (hf n).continuous
  have hMass : H1Mass K (v n)=hF.toLp (f n):=Lp.ext ((H1_smooth_mass_ae K (f n) (hf n)).trans hF.coeFn_toLp.symm)
  change (Real.pi^2/C^2)*‖convexRemainderLp K (H1Mass K (v n))‖^2≤‖partialMap K.carrier 1 (v n).val‖^2
  rw [hMass,convex_remainderLp_of_memLp K (hf n).continuous.measurable hF,real_memLp_norm_sq_integral]
  change _≤‖partialMap K.carrier 1 (H1SmoothValue K (f n) (hf n)).val‖^2
  rw [smooth_H1_partial_norm_sq]
  exact convex_fiber_integrated_poincare K hC hWidth (hf n)
theorem convex_vertical_zero_profile (K : Region 2) {C : ℝ} (hC : 0<C)
    (hWidth : ∀ x,sSup (convexOpenFiber K x)-sInf (convexOpenFiber K x)≤C)
    (u : H1 K) (h0 : partialMap K.carrier 1 u.val=0) :
    H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>convexFiberMean K (H1Mass K u) (euclideanX z) := by
  have H:=convex_fiber_PH1_poincare K hC hWidth u
  rw [h0,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at H
  have hp : 0<Real.pi^2/C^2:=div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hC)
  have hz : convexRemainderLp K (H1Mass K u)=0 := by
    apply norm_eq_zero.mp
    have L:=nonpos_of_mul_nonpos_right H hp
    nlinarith [norm_nonneg (convexRemainderLp K (H1Mass K u))]
  have hA:=convex_remainderLp_ae K (H1Mass K u)
  rw [hz] at hA
  filter_upwards [hA,Lp.coeFn_zero (μ:=BulkMeasure K.carrier) (p:=2) (E:=ℝ)] with z hA hz
  unfold convexFiberRemainder at hA
  rw [hz] at hA
  exact sub_eq_zero.mp hA.symm
#print axioms convex_fiber_integrated_poincare
#print axioms convex_fiber_PH1_poincare
#print axioms convex_vertical_zero_profile
end RobinFull
