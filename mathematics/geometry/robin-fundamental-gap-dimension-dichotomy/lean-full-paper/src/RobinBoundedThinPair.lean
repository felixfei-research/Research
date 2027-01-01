import RobinBoundedTrialEigenUpper
import RobinBoundedThinEigenEnergy
import RobinThinLimitCompactPair
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem bounded_thin_actual_pair (K : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0≤β n) {M : ℝ} (hM : 0≤M)
    (hRatio : ∀ n,β n/alignedThickness (K n)≤M)
    (hThin : Tendsto (fun n=>alignedThickness (K n)) atTop (𝓝 0)) :
    ∃ u : (n:ℕ)→Fin 2→H1 (alignedRobinRegion (K n)),
      (∀ n,Orthonormal ℝ (H1Mass (alignedRobinRegion (K n))∘u n)) ∧
      (∀ n i,WeakRobinEigen (alignedRobinCentered (K n)) (β n)
        (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val) (u n i)) ∧
      (∀ n i,‖boundedThinLift (K n) (u n i)‖≤Real.sqrt (1+boundedTrialUpper M)) ∧
      (∀ i,Tendsto (fun n=>‖partialMap (boundedThinRegion (K n)).carrier 1
        (boundedThinLift (K n) (u n i)).val‖) atTop (𝓝 0)) := by
  have H (n : ℕ) := robin_physical_eigenpair (alignedRobinCentered (K n)) (hβ n)
  choose a b ha hb hab hea heb using H
  let u (n : ℕ) : Fin 2→H1 (alignedRobinRegion (K n)) := ![a n,b n]
  have hO (n : ℕ) : Orthonormal ℝ (H1Mass (alignedRobinRegion (K n))∘u n) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪H1Mass _ (a n),H1Mass _ (a n)⟫_ℝ=1
      rw [real_inner_self_eq_norm_sq,ha n];norm_num
    · exact hab n
    · change ⟪H1Mass _ (b n),H1Mass _ (a n)⟫_ℝ=0
      rw [real_inner_comm];exact hab n
    · change ⟪H1Mass _ (b n),H1Mass _ (b n)⟫_ℝ=1
      rw [real_inner_self_eq_norm_sq,hb n];norm_num
  have he (n : ℕ) (i : Fin 2) : WeakRobinEigen (alignedRobinCentered (K n)) (β n)
      (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val) (u n i) := by
    fin_cases i
    · exact hea n
    · exact heb n
  have hC (n : ℕ) (i : Fin 2) : robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val≤boundedTrialUpper M := by
    have H:=bounded_trial_actual_second_upper (K n) (hβ n) hM (hRatio n)
    fin_cases i
    · exact (robin_first_le_second (alignedRobinCentered (K n)) (hβ n)).trans H
    · exact H
  have E (n : ℕ) (i : Fin 2) := bounded_thin_lift_energy (K n) (hβ n) (he n i) ((hO n).norm_eq_one i) (hC n i)
  refine ⟨u,hO,he,?_,?_⟩
  · intro n i
    exact (Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg ‖boundedThinLift (K n) (u n i)‖, (E n i).1])).mpr (E n i).1
  · intro i
    have hC0 : 0≤boundedTrialUpper M := (robin_eigenvalue_nonnegative (alignedRobinCentered (K 0)) (hβ 0) 0).trans (hC 0 0)
    have hs : Tendsto (fun n=>alignedThickness (K n)*Real.sqrt (boundedTrialUpper M)) atTop (𝓝 0) := by
      simpa using hThin.mul_const (Real.sqrt (boundedTrialUpper M))
    apply squeeze_zero (fun _=>norm_nonneg _) _ hs
    intro n
    have hR : 0≤alignedThickness (K n)*Real.sqrt (boundedTrialUpper M):=mul_nonneg (aligned_thickness_spec (K n)).2.1.le (Real.sqrt_nonneg _)
    have hSq : ‖partialMap (boundedThinRegion (K n)).carrier 1 (boundedThinLift (K n) (u n i)).val‖^2≤
        (alignedThickness (K n)*Real.sqrt (boundedTrialUpper M))^2 := by
      rw [mul_pow,Real.sq_sqrt hC0]
      exact (E n i).2
    nlinarith [norm_nonneg (partialMap (boundedThinRegion (K n)).carrier 1 (boundedThinLift (K n) (u n i)).val)]
#print axioms bounded_thin_actual_pair
end RobinFull
