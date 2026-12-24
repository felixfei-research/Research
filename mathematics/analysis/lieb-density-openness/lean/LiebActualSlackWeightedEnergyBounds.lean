import LiebActualSlackEnergyMinkowski

/-! Exact vector L² estimates of the literal weighted theta and h
derivative fields at the original root nodes. These are the
small-slack estimates in the manuscript, not unweighted derivatives. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_weighted_theta_jet_majorization (δ : ℝ) (r t : ActualPhysicalRootApprox d)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x) (j:J) :
    ∀ᵐ x ∂volume,|actualWeightedThetaJet δ r t j x|≤
      |t.df j x-r.df j x|+|actualRootLossJet r t j x| := by
  filter_upwards [actual_weighted_theta_jet_nodes δ r t hr ht j] with x hx
  by_cases hR : 0<r.f x
  · have h := actual_weighted_theta_gradient_bound δ (r.f x) (t.f x) hδ hδ1 hR (ht x) (r.df j x) (actualPhysicalMinJet r t j x)
    have hL : r.f x * ‖(slackC δ/r.f x) •
        (actualPhysicalMinJet r t j x-(min (r.f x) (t.f x)/r.f x) • r.df j x)‖=|actualWeightedThetaJet δ r t j x| := by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg (show 0≤slackC δ from Real.sqrt_nonneg _) hR.le)]
      have he : r.f x*(slackC δ/r.f x)=slackC δ := by field_simp
      rw [←mul_assoc,he]
      unfold actualWeightedThetaJet slackMinRatio
      rw [if_pos hR,abs_mul,abs_of_nonneg (show 0≤slackC δ from Real.sqrt_nonneg _)]
      simp only [Real.norm_eq_abs,smul_eq_mul]
    dsimp only at h
    rw [hL] at h
    have hM : ‖actualPhysicalMinJet r t j x-r.df j x‖≤|t.df j x-r.df j x| := by
      unfold actualPhysicalMinJet
      split_ifs <;> simp [Real.norm_eq_abs,abs_nonneg]
    have hLoss : max (r.f x-t.f x) 0/r.f x*‖r.df j x‖=|actualRootLossJet r t j x| := by
      simp only [actualRootLossJet,slackLoss,if_pos hR,abs_mul,Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (le_max_right _ _) hR.le)]
    rw [hLoss] at h
    exact h.trans (add_le_add_right hM _)
  · rw [hx (le_antisymm (le_of_not_gt hR) (hr x)),abs_zero]
    positivity

theorem actual_weighted_h_jet_majorization (δ : ℝ) (r t : ActualPhysicalRootApprox d)
    (hδ : 0<δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x) (j:J) (x:E) :
    |actualWeightedHJet δ r t j x|≤(1/δ)*|actualWeightedThetaJet δ r t j x| := by
  have h := actual_slack_partition_bounds δ (r.f x) (t.f x) hδ.le hδ1 (hr x) (ht x)
  have hh : 0<slackH δ (r.f x) (t.f x) := hδ.trans_le h.2.2.2.2.2.1
  have hRatio : slackTheta δ (r.f x) (t.f x)/slackH δ (r.f x) (t.f x)≤1/δ :=
    (div_le_div_iff₀ hh hδ).mpr ((mul_le_of_le_one_left hδ.le h.2.1).trans (by simpa using h.2.2.2.2.2.1))
  unfold actualWeightedHJet
  rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg h.1 hh.le)]
  exact mul_le_mul_of_nonneg_right hRatio (abs_nonneg _)

theorem actual_weighted_theta_h_vector_energy (δ : ℝ) (r t : ActualPhysicalRootApprox d)
    (hδ : 0<δ) (hδ1 : δ≤1) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x) :
    Real.sqrt (∑ j:J,∫ x,(actualWeightedThetaJet δ r t j x)^2)≤actualRootSlackE r t ∧
    Real.sqrt (∑ j:J,∫ x,(actualWeightedHJet δ r t j x)^2)≤actualRootSlackE r t/δ := by
  let A j := ∫ x:E,(t.df j x-r.df j x)^2 ∂volume
  let B j := ∫ x:E,(actualRootLossJet r t j x)^2 ∂volume
  let C j := ∫ x:E,(actualWeightedThetaJet δ r t j x)^2 ∂volume
  let H j := ∫ x:E,(actualWeightedHJet δ r t j x)^2 ∂volume
  have hA (j:J) : 0≤A j := integral_nonneg fun x=>sq_nonneg _
  have hB (j:J) : 0≤B j := integral_nonneg fun x=>sq_nonneg _
  have hC (j:J) : 0≤C j := integral_nonneg fun x=>sq_nonneg _
  have hH (j:J) : 0≤H j := integral_nonneg fun x=>sq_nonneg _
  have hθ (j:J) : Real.sqrt (C j)≤Real.sqrt (A j)+Real.sqrt (B j) :=
    actual_scalar_L2_sqrt_triangle_majorized volume _ _ _
      (actual_weighted_slack_jet_data δ r t hδ hδ1 hr ht j).2.1 ((t.dfMem j).sub (r.dfMem j))
      (actual_root_loss_jet_mem r t hr ht j) (actual_weighted_theta_jet_majorization δ r t hδ.le hδ1 hr ht j)
  have h1 := actual_finite_sqrt_minkowski A B C hA hB hC hθ
  have hE : Real.sqrt (∑ j,C j)≤actualRootSlackE r t := by
    unfold actualRootSlackE
    exact h1.trans (add_le_add_right (Real.sqrt_le_sqrt (le_add_of_nonneg_left (integral_nonneg fun x=>sq_nonneg (t.f x-r.f x)))) _)
  have hh (j:J) : Real.sqrt (H j)≤(1/δ)*Real.sqrt (C j) :=
    actual_scalar_L2_sqrt_scaled_majorized volume _ _
      (actual_weighted_slack_jet_data δ r t hδ hδ1 hr ht j).2.2.2.1
      (actual_weighted_slack_jet_data δ r t hδ hδ1 hr ht j).2.1 (1/δ) (by positivity)
      (Eventually.of_forall (actual_weighted_h_jet_majorization δ r t hδ hδ1 hr ht j))
  have hHs : (∑ j,H j)≤(1/δ)^2*∑ j,C j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hx := (sq_le_sq₀ (Real.sqrt_nonneg (H j)) (by positivity : 0≤(1/δ)*Real.sqrt (C j))).mpr (hh j)
    rwa [Real.sq_sqrt (hH j),mul_pow,Real.sq_sqrt (hC j)] at hx
  have hHs' : Real.sqrt (∑ j,H j)≤(1/δ)*Real.sqrt (∑ j,C j) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rwa [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun j _=>hC j)]
  refine ⟨hE,?_⟩
  calc
    _ ≤ (1/δ)*Real.sqrt (∑ j,C j) := hHs'
    _ ≤ (1/δ)*actualRootSlackE r t := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

#print axioms actual_weighted_theta_jet_majorization
#print axioms actual_weighted_h_jet_majorization
#print axioms actual_weighted_theta_h_vector_energy
end LiebFiniteSpinSewing
