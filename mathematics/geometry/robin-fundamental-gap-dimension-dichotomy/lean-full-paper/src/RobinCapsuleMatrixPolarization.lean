import RobinCapsuleNormMatrixReadout
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule EndoConnected
set_option maxHeartbeats 2100000
theorem cap_boundary_smooth_add (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f g:Ambient d→ℝ} (hf:Continuous f) (hg:Continuous g):
    capBoundarySmooth d hε hD (f+g) (hf.add hg)=capBoundarySmooth d hε hD f hf+capBoundarySmooth d hε hD g hg := by
  apply Lp.ext
  filter_upwards [cap_boundary_smooth_ae d hε hD (hf.add hg),cap_boundary_smooth_ae d hε hD hf,
    cap_boundary_smooth_ae d hε hD hg,Lp.coeFn_add (capBoundarySmooth d hε hD f hf) (capBoundarySmooth d hε hD g hg)] with z h1 h2 h3 h4
  change capBoundarySmooth d hε hD (fun x=>f x+g x) (hf.add hg) z=_
  rw [h1,h4]
  change capsuleNormal d D ε z 0*(f z+g z)=capBoundarySmooth d hε hD f hf z+capBoundarySmooth d hε hD g hg z
  rw [h2,h3];ring
theorem cap_norm_mass_polar (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f g:Ambient d→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g):
    capNormalizedMassBil d hε hD (H1SmoothValue _ f hf) (H1SmoothValue _ g hg)=
      (capNormMass d D ε (f+g)-capNormMass d D ε f-capNormMass d D ε g)/2 := by
  rw [←cap_norm_mass_diagonal d hε hD (f:=f+g) (hf.add hg),←cap_norm_mass_diagonal d hε hD hf,←cap_norm_mass_diagonal d hε hD hg,H1_smooth_value_add _ (f:=f) (g:=g) hf hg]
  unfold capNormalizedMassBil
  simp_rw [map_add,inner_add_left,inner_add_right,real_inner_comm (H1Mass _ (H1SmoothValue _ g hg)) (H1Mass _ (H1SmoothValue _ f hf))]
  ring
theorem cap_norm_form_polar (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) {f g:Ambient d→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g):
    capNormFormBil d hε hD β (H1SmoothValue _ f hf) (H1SmoothValue _ g hg)
      (capBoundarySmooth d hε hD f hf.continuous) (capBoundarySmooth d hε hD g hg.continuous)=
      (capNormForm d D ε β (f+g)-capNormForm d D ε β f-capNormForm d D ε β g)/2 := by
  rw [←cap_norm_form_diagonal d hε hD (f:=f+g) (hf.add hg),←cap_norm_form_diagonal d hε hD hf,←cap_norm_form_diagonal d hε hD hg,H1_smooth_value_add _ (f:=f) (g:=g) hf hg,
    cap_boundary_smooth_add d hε hD hf.continuous hg.continuous]
  unfold capNormFormBil
  simp_rw [Submodule.coe_add,map_add,inner_add_left,inner_add_right]
  have E (i:Fin (d+2)):
      ⟪partialMap (capsuleActualCentered d D ε hε hD).region.carrier i (H1SmoothValue _ g hg).val,
        partialMap (capsuleActualCentered d D ε hε hD).region.carrier i (H1SmoothValue _ f hf).val⟫_ℝ=
      ⟪partialMap (capsuleActualCentered d D ε hε hD).region.carrier i (H1SmoothValue _ f hf).val,
        partialMap (capsuleActualCentered d D ε hε hD).region.carrier i (H1SmoothValue _ g hg).val⟫_ℝ:=real_inner_comm _ _
  simp_rw [E,Finset.sum_add_distrib,real_inner_comm (capBoundarySmooth d hε hD g hg.continuous) (capBoundarySmooth d hε hD f hf.continuous)]
  ring
#print axioms cap_boundary_smooth_add
#print axioms cap_norm_mass_polar
#print axioms cap_norm_form_polar
end RobinFull
