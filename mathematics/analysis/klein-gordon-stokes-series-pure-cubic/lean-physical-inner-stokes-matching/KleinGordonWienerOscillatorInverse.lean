import KleinGordonOscillatorDecayInverse
import KleinGordonPhysicalAxisBorelSolution

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1200000

/-- Exact all-mode Wiener inverse estimate for the noncentral oscillatory
operator: summation is taken only after the actual integrable forcing
norm, so there is no interchange of a sum and modewise supremum. -/
theorem wiener_oscillator_inverse_bound
    (d d1 f : ℝ→Wiener) (x : ℝ) (S : Set ℤ) (ω : ℤ→ℝ) (hω : ∀ n∈S,1≤ω n)
    (hd : ∀ n∈S, ∀ t∈Ici x, HasDerivAt (fun t=>d t n) (d1 t n) t)
    (hd1 : ∀ n∈S, ∀ t∈Ici x, HasDerivAt (fun t=>d1 t n)
      (f t n-((ω n:ℂ)^2)*d t n) t)
    (hT : ∀ n∈S,Tendsto (fun t=>d t n) atTop (nhds 0))
    (hT1 : ∀ n∈S,Tendsto (fun t=>d1 t n) atTop (nhds 0))
    (hf : IntegrableOn f (Ioi x))
    (hSupport : ∀ n∉S,d x n=0) :
    ‖d x‖≤∫ t in Ioi x,‖f t‖ := by
  have hfi (n : ℤ) : IntegrableOn (fun t=>‖f t n‖) (Ioi x) :=
    ((wienerCoordinate n).integrable_comp hf).norm
  have hmode (n : ℤ) : ‖d x n‖≤∫ t in Ioi x,‖f t n‖ := by
    by_cases hn : n∈S
    · have hωp := zero_lt_one.trans_le (hω n hn)
      have hi := oscillator_decay_norm_le (fun t=>d t n) (fun t=>d1 t n)
        (fun t=>f t n) (ω n) x hωp (hd n hn) (hd1 n hn) (hT n hn) (hT1 n hn)
        ((wienerCoordinate n).integrable_comp hf)
      refine hi.trans ?_
      apply mul_le_of_le_one_left (integral_nonneg (fun _=>norm_nonneg _))
      exact (div_le_one hωp).2 (hω n hn)
    · rw [hSupport n hn,norm_zero]
      exact integral_nonneg (fun _=>norm_nonneg _)
  rw [wiener_norm_eq]
  apply (wiener_summable (d x)).tsum_le_of_sum_le
  intro s
  refine (Finset.sum_le_sum (fun n _=>hmode n)).trans ?_
  rw [←integral_finset_sum s (fun n _=>hfi n)]
  apply integral_mono_ae (integrable_finset_sum s (fun n _=>hfi n)) hf.norm
  filter_upwards with t
  rw [wiener_norm_eq]
  exact Summable.sum_le_tsum s (fun n _=>norm_nonneg _) (wiener_summable (f t))

end KGActual
#print axioms KGActual.wiener_oscillator_inverse_bound
