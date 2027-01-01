import RobinLocalizedSurplusIdentity
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1700000
theorem local_trial_surplus_readout (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    (hl:0<l) (ht:t<1) {g:ℝ→ℝ} (hg:Measurable g)
    (hSupp:∀ x∉Icc l t,g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)=0)
    (u:H1 (alignedRobinRegion K)) {f:ℝ→ℝ}
    (hf:∀ x,f x=g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/
      sqrt (alignedLocalizationRadius K β*alignedThickness K))
    (hCont:Continuous (localPhysicalTrial K β l t f)) {C:ℝ} (hC:0≤C) (hG:∀ z, |localPhysicalTrial K β l t f z|≤C) :
    (alignedLocalizationRadius K β)^2*β*(∫ z,(1-|alignedNy K z|)*localPhysicalTrial K β l t f z*
      H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)=
      (∫ s,localizedSurplusWeight K β hβ (0:Fin 2) g s*localizedEndpointTrace K β hβ u (0:Fin 2) s)+
      (∫ s,localizedSurplusWeight K β hβ (1:Fin 2) g s*localizedEndpointTrace K β hβ u (1:Fin 2) s) := by
  let F:=localPhysicalTrial K β l t f
  let P:=alignedRobinCentered K
  have hSf:∀ x∉Icc l t,f x=0:=by intro x hx;rw [hf,hSupp x hx,zero_div]
  have hI:Integrable (fun z=>F z*H1Trace P u z) (alignedSurface K):=
    ((Lp.memLp (H1Trace P u)).integrable (by norm_num)).bdd_mul' hCont.aestronglyMeasurable (ae_of_all _ hG)
  have hZ:∀ z,euclideanX z∉Ioo (0:ℝ) 1→F z*H1Trace P u z=0:=by
    intro z hz
    have hx:euclideanX z∉Icc l t:=fun h=>hz ⟨hl.trans_le h.1,h.2.trans_lt ht⟩
    rw [show F z=0 by simp [F,localPhysicalTrial,clampedModeTrial,hSf _ hx,hx],zero_mul]
  have H:=aligned_surplus_coarea K (hCont.measurable.mul (Lp.stronglyMeasurable (H1Trace P u)).measurable) hI hZ
  have h0:=localized_surplus_single K hβ (0:Fin 2) u hg
  have h1:=localized_surplus_single K hβ (1:Fin 2) u hg
  change _=(∫ s,localizedSurplusWeight K β hβ 0 g s*localizedEndpointTrace K β hβ u 0 s)+
    (∫ s,localizedSurplusWeight K β hβ 1 g s*localizedEndpointTrace K β hβ u 1 s)
  rw [h0,h1,←mul_add]
  congr 1
  change (∫ z,(1-|alignedNy K z|)*F z*H1Trace P u z ∂alignedSurface K)=_
  rw [show (∫ z,(1-|alignedNy K z|)*F z*H1Trace P u z ∂alignedSurface K)=
    ∫ z,(1-|alignedNy K z|)*(F z*H1Trace P u z) ∂alignedSurface K by apply integral_congr_ae;exact ae_of_all _ fun z=>by ring,H]
  rw [add_comm]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    have hW:=aligned_width_positive K hx
    have hLR:K.floor x<K.roof x:=by simpa [DiameterAlignedBody.width,sub_pos] using hW
    have hV:=local_physical_trial_value (β:=β) K hSf hx (show K.floor x∈Icc (K.floor x) (K.roof x) from ⟨le_rfl,hLR.le⟩)
    change localPhysicalTrial K β l t f (planeCart x (K.floor x))=_ at hV
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,endpointMap]
    rw [show alignedFloorMap K x=planeCart x (K.floor x) by simp [alignedFloorMap,alignedFloorExt,hx],hV,(slice_mode_endpoint_values (β:=β) hLR).1,hf]
    ring
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    have hW:=aligned_width_positive K hx
    have hLR:K.floor x<K.roof x:=by simpa [DiameterAlignedBody.width,sub_pos] using hW
    have hV:=local_physical_trial_value (β:=β) K hSf hx (show K.roof x∈Icc (K.floor x) (K.roof x) from ⟨hLR.le,le_rfl⟩)
    change localPhysicalTrial K β l t f (planeCart x (K.roof x))=_ at hV
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,endpointMap]
    rw [show alignedRoofMap K x=planeCart x (K.roof x) by simp [alignedRoofMap,alignedRoofExt,hx],hV,(slice_mode_endpoint_values (β:=β) hLR).2,hf]
    ring
#print axioms local_trial_surplus_readout
end RobinFull
