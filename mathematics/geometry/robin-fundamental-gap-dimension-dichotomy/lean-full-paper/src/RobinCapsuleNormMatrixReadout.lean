import RobinCapsuleNormalizedMatrices
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule EndoConnected
set_option maxHeartbeats 2400000
theorem cap_norm_mass_diagonal (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    capNormalizedMassBil d hε hD (H1SmoothValue _ f hf) (H1SmoothValue _ f hf)=capNormMass d D ε f := by
  unfold capNormalizedMassBil capNormMass
  rw [real_inner_self_eq_norm_sq,cap_smooth_mass]
  rfl
theorem cap_norm_form_diagonal (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    capNormFormBil d hε hD β (H1SmoothValue _ f hf) (H1SmoothValue _ f hf)
      (capBoundarySmooth d hε hD f hf.continuous) (capBoundarySmooth d hε hD f hf.continuous)=capNormForm d D ε β f := by
  let K:=capsuleActualCentered d D ε hε hD
  let u:=H1SmoothValue K.region f hf
  have hgrad:(∑ i:Fin (d+2),‖partialMap K.region.carrier i u.val‖^2)=∫ z in actualCapsule d D ε,gradientSq f z:=by
    simp_rw [show u=H1SmoothValue K.region f hf from rfl,smooth_H1_partial_norm_sq]
    unfold gradientSq
    rw [integral_finset_sum]
    · rfl
    intro i hi
    exact (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet (partial_continuous hf i)).integrable_sq
  have hb:‖capBoundarySmooth d hε hD f hf.continuous‖^2=∫ z,(capsuleNormal d D ε z 0)^2*f z^2 ∂surfaceMeasure K:=by
    rw [endo_Lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [cap_boundary_smooth_ae d hε hD hf.continuous] with z hz
    rw [hz,mul_pow]
  unfold capNormFormBil capNormForm capNormGrad
  simp_rw [real_inner_self_eq_norm_sq]
  rw [hgrad,hb,add_div,mul_div_assoc,cap_norm_end_readout d hε hD hf]
theorem cap_norm_mass_matrix (d N:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Fin N→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (x:Fin N→ℝ):
    capNormMass d D ε (smoothCombination f x)=matrixForm (fun i j=>capNormalizedMassBil d hε hD (H1SmoothValue _ (f i) (hf i)) (H1SmoothValue _ (f j) (hf j))) x := by
  rw [←cap_norm_mass_diagonal d hε hD (smooth_combination_smooth hf x),H1_smooth_combination _ hf x]
  unfold capNormalizedMassBil
  rw [real_inner_self_eq_norm_sq,robin_mass_matrix]
  unfold matrixForm
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
theorem cap_norm_form_matrix (d N:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Fin N→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) (x:Fin N→ℝ):
    capNormForm d D ε β (smoothCombination f x)=matrixForm (fun i j=>capNormFormBil d hε hD β
      (H1SmoothValue _ (f i) (hf i)) (H1SmoothValue _ (f j) (hf j)) (capBoundarySmooth d hε hD (f i) (hf i).continuous) (capBoundarySmooth d hε hD (f j) (hf j).continuous)) x := by
  rw [←cap_norm_form_diagonal d hε hD (smooth_combination_smooth hf x),H1_smooth_combination _ hf x,cap_boundary_smooth_combo d N hε hD hf x]
  let K:=capsuleActualCentered d D ε hε hD
  let u:=fun i=>H1SmoothValue K.region (f i) (hf i)
  let b:=fun i=>capBoundarySmooth d hε hD (f i) (hf i).continuous
  have h1 (p:Fin (d+2)):‖partialMap K.region.carrier p (∑ i,x i•u i).val‖^2=
      ∑ i,∑ j,(x i*x j)*⟪partialMap K.region.carrier p (u i).val,partialMap K.region.carrier p (u j).val⟫_ℝ := by
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul]
    exact norm_linear_combination_matrix _ x
  have h2:‖∑ i,x i•b i‖^2=∑ i,∑ j,(x i*x j)*⟪b i,b j⟫_ℝ:=norm_linear_combination_matrix _ x
  change ((∑ p:Fin (d+2),⟪partialMap _ p (∑ i,x i•u i).val,partialMap _ p (∑ i,x i•u i).val⟫_ℝ)+β*⟪∑ i,x i•b i,∑ i,x i•b i⟫_ℝ)/ε^(d+1)=_
  simp_rw [real_inner_self_eq_norm_sq,h1,h2]
  unfold matrixForm capNormFormBil
  simp_rw [add_div,mul_add,Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro p hp
    ring
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    ring
#print axioms cap_norm_mass_diagonal
#print axioms cap_norm_form_diagonal
#print axioms cap_norm_mass_matrix
#print axioms cap_norm_form_matrix
end RobinFull
