import RobinAlignedWeightedFiberLower
import RobinWeightedL2Continuous
import RobinAlignedRemainderMap
import RobinThinBulkReadout
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem aligned_smooth_vertical_partial {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) (z : Point 2) :
    lineDeriv ℝ f z (planeCart 0 1)=bulkPartial (1:Fin 2) f z := by
  rw [(hf.differentiable (by norm_num) z).lineDeriv_eq_fderiv]
  unfold bulkPartial
  congr 1
  ext i
  fin_cases i <;> simp [planeCart,EuclideanSpace.single_apply]
theorem aligned_physical_fiber_lower (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β)
    (u : H1 (alignedRobinRegion K)) {a b : ℝ→ℝ} (ha : Measurable a) (hb : Measurable b)
    {C : ℝ} (hC : 0≤C) (ha0 : ∀ x,0≤a x) (hb0 : ∀ x,0≤b x) (haB : ∀ x,a x≤C) (hbB : ∀ x,b x≤C)
    (haL : ∀ x∈Ioo (0:ℝ) 1,a x≤alignedFiberGround K β x)
    (hbL : ∀ x∈Ioo (0:ℝ) 1,b x≤alignedFiberGap K β x) :
    (∫ z,a (euclideanX z)*(H1Mass (alignedRobinRegion K) u z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)+
      (∫ z,b (euclideanX z)*(alignedRemainderLp K β (H1Mass (alignedRobinRegion K) u) z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)≤
      ‖partialMap (alignedRobinRegion K).carrier (1:Fin 2) u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2 := by
  let J:=alignedRobinRegion K
  let Cn:=alignedRobinCentered K
  let μ:=BulkMeasure J.carrier
  obtain ⟨f,hf,hLim⟩:=H1_smooth_dense_sequence J u
  let v:=fun n=>H1SmoothValue J (f n) (hf n)
  have hV : Tendsto v atTop (𝓝 u):=hLim
  have hm : Tendsto (fun n=>H1Mass J (v n)) atTop (𝓝 (H1Mass J u)):=
    (H1Mass J).continuous.continuousAt.tendsto.comp hV
  have hR : Tendsto (fun n=>alignedRemainderLp K β (H1Mass J (v n))) atTop (𝓝 (alignedRemainderLp K β (H1Mass J u))):=
    (aligned_remainderLp_lipschitz K β).continuous.continuousAt.tendsto.comp hm
  have haC:=real_L2_weight_continuous μ (ha.comp euclideanX_lipschitz.continuous.measurable) hC
    (fun z=>ha0 (euclideanX z)) (fun z=>haB (euclideanX z))
  have hbC:=real_L2_weight_continuous μ (hb.comp euclideanX_lipschitz.continuous.measurable) hC
    (fun z=>hb0 (euclideanX z)) (fun z=>hbB (euclideanX z))
  have hLeft:= (haC.continuousAt.tendsto.comp hm).add (hbC.continuousAt.tendsto.comp hR)
  let P := (partialMap J.carrier (1:Fin 2)).comp (H1 J).subtypeL
  have hP : Tendsto (fun n=>P (v n)) atTop (𝓝 (P u)):=P.continuous.continuousAt.tendsto.comp hV
  have hT : Tendsto (fun n=>H1Trace Cn (v n)) atTop (𝓝 (H1Trace Cn u)):=
    (H1Trace Cn).continuous.continuousAt.tendsto.comp hV
  have hRight := (hP.norm.pow 2).add (tendsto_const_nhds (x:=β) |>.mul (hT.norm.pow 2))
  apply le_of_tendsto_of_tendsto hLeft hRight
  apply Eventually.of_forall
  intro n
  have hF : MemLp (f n) 2 μ:=cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (hf n).continuous
  have hMass : H1Mass J (v n)=hF.toLp (f n):=Lp.ext ((H1_smooth_mass_ae J (f n) (hf n)).trans hF.coeFn_toLp.symm)
  have hRem := aligned_remainderLp_of_memLp K β (hf n).continuous.measurable hF
  have H:=aligned_weighted_fiber_lower K hβ (hf n) ha hb hC
      (fun x=>by rw [abs_of_nonneg (ha0 x)]; exact haB x)
      (fun x=>by rw [abs_of_nonneg (hb0 x)]; exact hbB x) haL hbL
  change (∫ z,a (euclideanX z)*(H1Mass J (v n) z)^2 ∂μ)+
      (∫ z,b (euclideanX z)*(alignedRemainderLp K β (H1Mass J (v n)) z)^2 ∂μ)≤
        ‖P (v n)‖^2+β*‖H1Trace Cn (v n)‖^2
  rw [hMass,hRem,real_memLp_weight_integral,real_memLp_weight_integral]
  change _≤‖partialMap J.carrier (1:Fin 2) (H1SmoothValue J (f n) (hf n)).val‖^2+β*‖H1Trace Cn (H1SmoothValue J (f n) (hf n))‖^2
  rw [smooth_H1_partial_norm_sq]
  have hTrace:=smooth_H1_trace_norm_sq Cn (hf n)
  change ‖H1Trace Cn (H1SmoothValue J (f n) (hf n))‖^2=_ at hTrace
  rw [hTrace]
  simp_rw [aligned_smooth_vertical_partial (hf n)] at H
  exact H
#print axioms aligned_smooth_vertical_partial
#print axioms aligned_physical_fiber_lower
end RobinFull
