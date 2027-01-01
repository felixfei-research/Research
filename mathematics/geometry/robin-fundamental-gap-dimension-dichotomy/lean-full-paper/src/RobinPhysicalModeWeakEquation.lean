import RobinLocalModeTrialReadouts
import RobinProjectedModeH1
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2000000
theorem physical_mode_weak_equation (K:DiameterAlignedBody) {β E l r:ℝ} (hβ:0<β)
    (hW:∀ x∈Icc l r,1/2≤physicalCoreWidth K x)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc l r,g x=0) (hCont:Continuous (localPhysicalTrial K β l r g))
    {C:ℝ} (hC:0≤C) (hG:∀ x,|g x|≤C)
    (u v:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:(H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] localPhysicalTrial K β l r g)
    (ht:(H1Trace (alignedRobinCentered K) v:Point 2→ℝ)=ᵐ[alignedSurface K] localPhysicalTrial K β l r g)
    (hp:∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
      fun z=>lineDeriv ℝ (localPhysicalTrial K β l r g) z (EuclideanSpace.single i 1)) :
    (∫ z,(lineDeriv ℝ (localPhysicalTrial K β l r g) z (EuclideanSpace.single (0:Fin 2) 1))*partialMap (alignedRobinRegion K).carrier 0 u.val z
      ∂BulkMeasure (alignedRobinRegion K).carrier)+
    (∫ z,(alignedFiberGround K β (euclideanX z)-E)*localPhysicalTrial K β l r g z*H1Mass (alignedRobinRegion K) u z
      ∂BulkMeasure (alignedRobinRegion K).carrier)+
    β*(∫ z,(1-|alignedNy K z|)*localPhysicalTrial K β l r g z*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)=0 := by
  let J:=alignedRobinRegion K
  let P:=alignedRobinCentered K
  let F:=localPhysicalTrial K β l r g
  let G (i:Fin 2) (z:Point 2):=lineDeriv ℝ F z (EuclideanSpace.single i 1)
  let μ:=BulkMeasure J.carrier
  let σ:=alignedSurface K
  let Q (z:Point 2):=alignedFiberGround K β (euclideanX z)*F z
  have hGm (i:Fin 2):MemLp (G i) 2 μ:=MemLp.ae_eq (hp i) (Lp.memLp (partialMap J.carrier i v.val))
  have hQ:MemLp Q 2 μ:=local_trial_ground_memLp K hβ hW hSupp hCont hC hG
  have hFm:MemLp F 2 μ:=MemLp.ae_eq hm (Lp.memLp (H1Mass J v))
  have hFs:MemLp F 2 σ:=MemLp.ae_eq ht (Lp.memLp (H1Trace P v))
  have hN:=(projected_mode_H1_identity K hβ.le u g F (G 1) hCont
    (fun x hx y hy=>local_physical_trial_value K hSupp hx hy)
    (fun x hx y hy=>local_trial_vertical_derivative K hSupp hx hy) (hGm 1) hQ)
  have hE:=hu v
  unfold robinBilinear at hE
  rw [Fin.sum_univ_two] at hE
  have hPart (i:Fin 2):⟪partialMap J.carrier i u.val,partialMap J.carrier i v.val⟫_ℝ=
      ∫ z,G i z*partialMap J.carrier i u.val z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp i] with z hz
    rw [show partialMap J.carrier i v.val z=G i z from hz]
    simp [RCLike.inner_apply,mul_comm]
  have hMass:⟪H1Mass J u,H1Mass J v⟫_ℝ=∫ z,F z*H1Mass J u z ∂μ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm] with z hz
    rw [show H1Mass J v z=F z from hz]
    simp [RCLike.inner_apply,mul_comm]
  have hTrace:⟪H1Trace P u,H1Trace P v⟫_ℝ=∫ z,F z*H1Trace P u z ∂σ:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with z hz
    rw [show H1Trace P v z=F z from hz]
    simp [RCLike.inner_apply,mul_comm]
  change ⟪partialMap J.carrier 0 u.val,partialMap J.carrier 0 v.val⟫_ℝ+
    ⟪partialMap J.carrier 1 u.val,partialMap J.carrier 1 v.val⟫_ℝ+β*⟪H1Trace P u,H1Trace P v⟫_ℝ=
      E*⟪H1Mass J u,H1Mass J v⟫_ℝ at hE
  rw [hPart 0,hPart 1,hMass,hTrace] at hE
  have hShift : (∫ z,(alignedFiberGround K β (euclideanX z)-E)*F z*H1Mass J u z ∂μ)=
      (∫ z,Q z*H1Mass J u z ∂μ)-E*(∫ z,F z*H1Mass J u z ∂μ):=by
    have h1:Integrable (fun z=>Q z*H1Mass J u z) μ:=hQ.integrable_mul (Lp.memLp (H1Mass J u))
    have h2:Integrable (fun z=>E*(F z*H1Mass J u z)) μ:=(hFm.integrable_mul (Lp.memLp (H1Mass J u))).const_mul E
    rw [←integral_const_mul,←integral_sub h1 h2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by unfold Q;ring
  have hS:Integrable (fun z=>F z*H1Trace P u z) σ:=hFs.integrable_mul (Lp.memLp _)
  have hSN:Integrable (fun z=>|alignedNy K z| *(F z*H1Trace P u z)) σ:=
    hS.bdd_mul' (continuous_abs.measurable.comp (aligned_Ny_measurable K)).aestronglyMeasurable
      (by filter_upwards [aligned_Ny_abs_le K] with z hz;simpa only [Real.norm_eq_abs,abs_abs] using hz)
  have hSurplus:(∫ z,(1-|alignedNy K z|)*F z*H1Trace P u z ∂σ)=
      (∫ z,F z*H1Trace P u z ∂σ)-(∫ z,|alignedNy K z| *(F z*H1Trace P u z) ∂σ):=by
    rw [←integral_sub hS hSN]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  change (∫ z,G 0 z*partialMap J.carrier 0 u.val z ∂μ)+_+β*_ =_
  rw [hShift,hSurplus]
  change (∫ z,G 1 z*partialMap J.carrier 1 u.val z ∂μ)+β*(∫ z,|alignedNy K z| *(F z*H1Trace P u z) ∂σ)=
      ∫ z,Q z*H1Mass J u z ∂μ at hN
  linarith only [hE,hN]
#print axioms physical_mode_weak_equation
end RobinFull
