import BosePerronPrereqs

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 3000000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem weighted_edgeMarked_heat_exact (A : Mat ι) (B : κ → Mat ι)
    (r : Mat ι →L[ℝ] ℝ) (hr : ∀ X, EntryNonneg X → 0 ≤ r X)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hB : ∀ d, EntryNonneg (B d)) :
    (∑' n : ℕ, ∑ d : Fin n → κ, ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (r (edgeMarkedTimeWord A B n 1 x d))) =
    ENNReal.ofReal (r (matExp (A+∑ d,B d) 1)) := by
  let F (n : ℕ) : ℝ≥0∞ := ∑ d : Fin n → κ, ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (r (edgeMarkedTimeWord A B n 1 x d))
  have hBsum : EntryNonneg (∑ d,B d) := by
    intro i j
    simpa only [Matrix.sum_apply] using Finset.sum_nonneg (fun d _ => hB d i j)
  have hTerm (n : ℕ) : F n = ENNReal.ofReal (r (simplexTerm A (∑ d,B d) n 1)) := by
    change F n = ENNReal.ofReal (r (∫ x in timeSimplex n 1, timeWord A (∑ d,B d) n 1 x))
    rw [← r.integral_comp_comm (simplexTerm_integrable A (∑ d,B d) n 1)]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · unfold F
      rw [← lintegral_finset_sum]
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (simplex_measurable n 1)] with x hx
        rw [← edgeMarkedDyson_sum A B n 1 x, map_sum, ENNReal.ofReal_sum_of_nonneg]
        intro d _
        exact hr _ (edgeMarkedTimeWord_nn_on A B hA hB n zero_le_one x hx d)
      · intro d _
        exact ((r.continuous.comp ((edgeMarkedWord_continuous A B n d).comp
          (continuous_const.prodMk continuous_id))).measurable).ennreal_ofReal
    · exact r.integrable_comp (simplexTerm_integrable A (∑ d,B d) n 1)
    · filter_upwards [ae_restrict_mem (simplex_measurable n 1)] with x hx
      exact hr _ (timeWord_nn_on A _ hA hBsum n zero_le_one x hx)
  have hnn (n : ℕ) : 0 ≤ r (simplexTerm A (∑ d,B d) n 1) := by
    change 0 ≤ r (∫ x in timeSimplex n 1, timeWord A (∑ d,B d) n 1 x)
    rw [← r.integral_comp_comm (simplexTerm_integrable A (∑ d,B d) n 1)]
    apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (simplex_measurable n 1)] with x hx
    exact hr _ (timeWord_nn_on A _ hA hBsum n zero_le_one x hx)
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp ((r.continuous.tendsto _).comp
    (dyson_exp_exact_tendsto A (∑ d,B d)))
  have ht' : Tendsto (fun n => ∑ j ∈ Finset.range (n+1), F j) atTop
      (𝓝 (ENNReal.ofReal (r (matExp (A+∑ d,B d) 1)))) := by
    convert ht using 1
    funext n
    simp_rw [hTerm,Function.comp_apply]
    change _ = ENNReal.ofReal (r (∑ j ∈ Finset.range (n+1), simplexTerm A (∑ d,B d) j 1))
    rw [map_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn j)]
  exact tendsto_nhds_unique
    ((ENNReal.tendsto_nat_tsum F).comp (tendsto_add_atTop_nat 1)) ht'

#print axioms weighted_edgeMarked_heat_exact
end BoseTransfer
