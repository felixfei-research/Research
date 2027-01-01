import RobinDivergentTrialUpper
import RobinLocalizedLiftEnergy
import RobinPhysicalEigenPair
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
def divergentC := coreShiftUpper coreBumpRatioConstant
theorem divergent_C_nonneg : 0≤divergentC := by unfold divergentC coreShiftUpper; have H:=core_bump_ratio_nonneg; positivity
theorem divergent_actual_pair (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (hLarge:∀ n,8≤(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n))
    (hR:∀ n,alignedThickness (K n)≤alignedLocalizationRadius (K n) (β n)) :
    ∃ u:(n:ℕ)→Fin 2→H1 (alignedRobinRegion (K n)),
      (∀ n,Orthonormal ℝ (H1Mass (alignedRobinRegion (K n))∘u n)) ∧
      (∀ n (i:Fin 2),WeakRobinEigen (alignedRobinCentered (K n)) (β n) (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val) (u n i)) ∧
      (∀ n (i:Fin 2), (alignedLocalizationRadius (K n) (β n))^2*
        (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val-alignedThreshold (K n) (β n))≤divergentC) ∧
      (∀ n (i:Fin 2),‖localizedLift (K n) (β n) (hβ n) (u n i)‖≤Real.sqrt (1+Real.pi^2+2*divergentC)) ∧
      (∀ n (i:Fin 2),‖alignedRemainderLp (K n) (β n) (H1Mass (alignedRobinRegion (K n)) (u n i))‖^2≤
        (divergentC/Real.pi^2)*(alignedThickness (K n)/alignedLocalizationRadius (K n) (β n))^2) := by
  have H (n : ℕ) := robin_physical_eigenpair (alignedRobinCentered (K n)) (hβ n).le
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
  have hC (n:ℕ) (i:Fin 2) : (alignedLocalizationRadius (K n) (β n))^2*
      (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val-alignedThreshold (K n) (β n))≤divergentC := by
    have H:=divergent_trial_actual_second_upper (K n) (hβ n) (hLarge n)
    have H' : robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val≤
        alignedThreshold (K n) (β n)+divergentC/(alignedLocalizationRadius (K n) (β n))^2 := by
      fin_cases i
      · exact (robin_first_le_second (alignedRobinCentered (K n)) (hβ n).le).trans H
      · exact H
    have hr:=aligned_localization_radius_pos (K n) (hβ n)
    have hh:robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val-alignedThreshold (K n) (β n)≤
      divergentC/(alignedLocalizationRadius (K n) (β n))^2:=by linarith
    rw [mul_comm];exact (le_div_iff₀ (sq_pos_of_pos hr)).mp hh
  have E (n:ℕ) (i:Fin 2) := localized_lift_energy (K n) (hβ n) divergent_C_nonneg (hR n) (u n i) (he n i) ((hO n).norm_eq_one i) (hC n i)
  refine ⟨u,hO,he,hC,fun n i=>?_,fun n i=>(E n i).2.2⟩
  exact (Real.le_sqrt (norm_nonneg _) (by have H:=divergent_C_nonneg; positivity)).mpr (E n i).2.1
#print axioms divergent_actual_pair
end RobinFull
