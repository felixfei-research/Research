import RobinMovingTrialLower
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem robin_trial_H1_bound (K : CenteredRegion dim) {β E : ℝ} (hβ : 0≤β) (hE : 0≤E)
    {N : ℕ} (u : Fin N→H1 K.region) (hu : Orthonormal ℝ (H1Mass K.region ∘ u))
    (hq : ∀ a : Fin N→ℝ,robinActualQ K β (∑ i,a i•u i)≤E*(∑ i,(a i)^2)) (i : Fin N) :
    ‖u i‖≤1+E := by
  classical
  have H := hq (fun j=>if j=i then 1 else 0)
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,ite_pow,
    one_pow,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] at H
  have hm := hu.norm_eq_one i
  change ‖massMap K.region.carrier (u i).val‖=1 at hm
  have hn := bulk_graph_norm_sq K.region.carrier (u i).val
  rw [hm] at hn
  unfold robinActualQ at H
  have hb : 0≤β*‖H1Trace K (u i)‖^2 := by positivity
  change ‖u i‖^2=1^2+∑ p : Fin dim,‖partialMap K.region.carrier p (u i).val‖^2 at hn
  nlinarith [norm_nonneg (u i)]
#print axioms robin_trial_H1_bound
end RobinFull
