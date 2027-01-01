import RobinCapsuleStripFubini
import RobinCapsuleMeanVariance
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2600000
def capStripRemainder (d:ℕ) (ε:ℝ) (f:Ambient d→ℝ) (p:ℝ×CrossSection d):ℝ:=
  f (capCrossPull d ε p)-capCrossMean d ε f p.1
def capAxialRemainderDeriv (d:ℕ) (ε:ℝ) (f:Ambient d→ℝ) (p:ℝ×CrossSection d):ℝ:=
  bulkPartial 0 f (capCrossPull d ε p)-deriv (capCrossMean d ε f) p.1
theorem cap_strip_remainder_continuous (d:ℕ) (ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    Continuous (capStripRemainder d ε f) ∧ Continuous (capAxialRemainderDeriv d ε f) :=
  ⟨(hf.continuous.comp (cap_cross_pull_continuous d ε)).sub ((cap_cross_mean_contDiff d ε hf).continuous.comp continuous_fst),
  ((partial_continuous hf 0).comp (cap_cross_pull_continuous d ε)).sub (((cap_cross_mean_contDiff d ε hf).continuous_deriv (by simp)).comp continuous_fst)⟩
theorem cap_strip_profile_mass (d:ℕ) (a ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,(capStripRemainder d ε f p)^2 ∂capStripMeasure d a)+omegaCross d*(∫ x in Ioo (-a) a,(capCrossMean d ε f x)^2)=
      ∫ p,f (capCrossPull d ε p)^2 ∂capStripMeasure d a := by
  have hC:Continuous (fun p=>(capStripRemainder d ε f p)^2):=(cap_strip_remainder_continuous d ε hf).1.pow 2
  have hF:Continuous (fun p=>f (capCrossPull d ε p)^2):=(hf.continuous.comp (cap_cross_pull_continuous d ε)).pow 2
  have hI:=cap_strip_integrable d a hC
  have hJ:=cap_strip_integrable d a hF
  unfold capStripMeasure
  rw [integral_prod _ hI,integral_prod _ hJ,←integral_const_mul,←integral_add hI.integral_prod_left ((continuous_const.mul ((cap_cross_mean_contDiff d ε hf).continuous.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    have H:=cap_cross_mean_variance d (g:=fun y=>f (capCrossPull d ε (x,y))) (cap_cross_chart_smooth d ε x hf).continuous
    exact H
theorem cap_strip_profile_axial (d:ℕ) (a ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,(capAxialRemainderDeriv d ε f p)^2 ∂capStripMeasure d a)+omegaCross d*(∫ x in Ioo (-a) a,(deriv (capCrossMean d ε f) x)^2)=
      ∫ p,(bulkPartial 0 f (capCrossPull d ε p))^2 ∂capStripMeasure d a := by
  have hC:Continuous (fun p=>(capAxialRemainderDeriv d ε f p)^2):=(cap_strip_remainder_continuous d ε hf).2.pow 2
  have hF:Continuous (fun p=>(bulkPartial 0 f (capCrossPull d ε p))^2):=((partial_continuous hf 0).comp (cap_cross_pull_continuous d ε)).pow 2
  have hI:=cap_strip_integrable d a hC
  have hJ:=cap_strip_integrable d a hF
  unfold capStripMeasure
  rw [integral_prod _ hI,integral_prod _ hJ,←integral_const_mul,←integral_add hI.integral_prod_left ((continuous_const.mul (((cap_cross_mean_contDiff d ε hf).continuous_deriv (by simp)).pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    have H:=cap_cross_mean_variance d (g:=fun y=>bulkPartial 0 f (capCrossPull d ε (x,y))) ((partial_continuous hf 0).comp ((cap_cross_pull_continuous d ε).comp (continuous_const.prodMk continuous_id)))
    dsimp at H
    rw [←cap_cross_mean_deriv d ε x hf] at H
    exact H
#print axioms cap_strip_remainder_continuous
#print axioms cap_strip_profile_mass
#print axioms cap_strip_profile_axial
end RobinFull
