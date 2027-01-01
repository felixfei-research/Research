import RobinCapsuleProfileCoercive
import RobinCapsuleProfileSeam
import RobinCapsuleNormalizedForms
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
theorem cap_strip_mass_le (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,f (capCrossPull d ε p)^2 ∂capStripMeasure d (D/2-ε))≤capNormMass d D ε f := by
  have H:=cap_strip_le_full d hε hD (F:=fun z=>f z^2) (hf.continuous.pow 2) (fun _=>sq_nonneg _)
  unfold capNormMass
  apply (le_div_iff₀ (pow_pos hε _)).2
  unfold capStripMeasure
  have hI:Integrable (fun p:ℝ×CrossSection d=>f (capCrossPull d ε p)^2) (capStripMeasure d (D/2-ε)):=cap_strip_integrable d _ ((hf.continuous.comp (cap_cross_pull_continuous d ε)).pow 2)
  rw [integral_prod _ hI,mul_comm]
  exact H
theorem cap_strip_axial_le (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,(bulkPartial 0 f (capCrossPull d ε p))^2 ∂capStripMeasure d (D/2-ε))≤capNormGrad d D ε f := by
  have H:=cap_strip_le_full d hε hD (F:=gradientSq f) (gradient_sq_continuous hf) (gradient_sq_nonneg f)
  unfold capNormGrad
  apply (le_div_iff₀ (pow_pos hε _)).2
  have hI:=cap_strip_integrable d (D/2-ε) (((partial_continuous hf 0).comp (cap_cross_pull_continuous d ε)).pow 2)
  have hJ:=cap_strip_integrable d (D/2-ε) ((gradient_sq_continuous hf).comp (cap_cross_pull_continuous d ε))
  have E:=integral_mono_ae hI hJ (ae_of_all _ fun p=>Finset.single_le_sum (fun j _=>sq_nonneg (bulkPartial j f (capCrossPull d ε p))) (Finset.mem_univ 0))
  have hK:=mul_le_mul_of_nonneg_right E (pow_nonneg hε.le (d+1))
  unfold capStripMeasure at hK
  rw [integral_prod _ hJ] at hK
  rw [mul_comm] at H
  exact hK.trans H
theorem cap_strip_transverse_le (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,∑ i:Fin (d+1),(bulkPartial i.succ f (capCrossPull d ε p))^2 ∂capStripMeasure d (D/2-ε))≤capNormGrad d D ε f := by
  have H:=cap_strip_le_full d hε hD (F:=gradientSq f) (gradient_sq_continuous hf) (gradient_sq_nonneg f)
  unfold capNormGrad
  apply (le_div_iff₀ (pow_pos hε _)).2
  have hG:Continuous (fun p:ℝ×CrossSection d=>∑ i:Fin (d+1),(bulkPartial i.succ f (capCrossPull d ε p))^2):=
    continuous_finset_sum _ fun i _=>((partial_continuous hf i.succ).comp (cap_cross_pull_continuous d ε)).pow 2
  have hI:=cap_strip_integrable d (D/2-ε) hG
  have hJ:=cap_strip_integrable d (D/2-ε) ((gradient_sq_continuous hf).comp (cap_cross_pull_continuous d ε))
  have E:=integral_mono_ae hI hJ (ae_of_all _ fun p=>by
    change ∑ i:Fin (d+1),(bulkPartial i.succ f (capCrossPull d ε p))^2≤gradientSq f (capCrossPull d ε p)
    unfold gradientSq
    rw [Fin.sum_univ_succ (fun i:Fin (d+2)=>(bulkPartial i f (capCrossPull d ε p))^2)]
    exact le_add_of_nonneg_left (sq_nonneg (bulkPartial (0:Fin (d+2)) f (capCrossPull d ε p))))
  have hK:=mul_le_mul_of_nonneg_right E (pow_nonneg hε.le (d+1))
  unfold capStripMeasure at hK
  rw [integral_prod _ hJ] at hK
  rw [mul_comm] at H
  exact hK.trans H
theorem cap_strip_seam_mass_bound (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let a:=D/2-ε
    let G:=f∘capCrossPull d ε
    (∫ y in ball (0:CrossSection d) 1,G (-a,y)^2+G (a,y)^2)≤(1/a+1)*capNormMass d D ε f+capNormGrad d D ε f := by
  dsimp only
  let a:=D/2-ε
  let G:=f∘capCrossPull d ε
  let H:=bulkPartial 0 f∘capCrossPull d ε
  have ha:0<a:=by dsimp [a];linarith
  have H1:=cap_strip_seam_bound d ha (δ:=1) zero_lt_one (hf.continuous.comp (cap_cross_pull_continuous d ε))
    ((partial_continuous hf 0).comp (cap_cross_pull_continuous d ε))
    (G:=G) (H:=H) (fun y=>hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))) (fun x y=>cap_axial_chart_deriv (ε•y) hf x)
  rw [div_one,one_mul] at H1
  exact H1.trans (add_le_add (mul_le_mul_of_nonneg_left (cap_strip_mass_le d hε hD hf) (by positivity)) (cap_strip_axial_le d hε hD hf))
#print axioms cap_strip_mass_le
#print axioms cap_strip_axial_le
#print axioms cap_strip_transverse_le
#print axioms cap_strip_seam_mass_bound
end RobinFull
