import LLLTensorLift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open scoped BigOperators
namespace LLLCharge
/-- Finite weighted Fourier charge estimate, retaining phases in the mode coefficients. -/
theorem weighted_mode_sum_sq {T : Type*} (s : Finset T) (w : T → ℝ) (c v : T → ℂ)
    (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, c i * v i‖ ^ 2 ≤
      (∑ i ∈ s, ‖c i‖ ^ 2 / w i) * (∑ i ∈ s, w i * ‖v i‖ ^ 2) := by
  let f := fun i => ‖c i‖ / Real.sqrt (w i)
  let g := fun i => Real.sqrt (w i) * ‖v i‖
  have hfg (i) (hi : i ∈ s) : f i * g i = ‖c i * v i‖ := by
    unfold f g
    rw [norm_mul, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (hw i hi)).ne']
  have hff (i) (hi : i ∈ s) : f i ^ 2 = ‖c i‖ ^ 2 / w i := by
    unfold f
    rw [div_pow, Real.sq_sqrt (hw i hi).le]
  have hgg (i) (hi : i ∈ s) : g i ^ 2 = w i * ‖v i‖ ^ 2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  have hs : (∑ i ∈ s, f i * g i) = ∑ i ∈ s, ‖c i * v i‖ := Finset.sum_congr rfl hfg
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [Finset.sum_congr rfl hff, Finset.sum_congr rfl hgg] at hc
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (hs.symm ▸ norm_sum_le s (fun i => c i * v i)) 2) hc

theorem weighted_mode_tsum_sq {T : Type*} (w : T → ℝ) (c v : T → ℂ)
    (hw : ∀ i, 0 < w i)
    (hc : Summable (fun i => ‖c i‖ ^ 2 / w i))
    (hv : Summable (fun i => w i * ‖v i‖ ^ 2))
    (hp : Summable (fun i => c i * v i)) :
    ‖∑' i, c i * v i‖ ^ 2 ≤
      (∑' i, ‖c i‖ ^ 2 / w i) * (∑' i, w i * ‖v i‖ ^ 2) := by
  apply le_of_tendsto_of_tendsto ((hp.hasSum.norm).pow 2) (Filter.Tendsto.mul hc.hasSum hv.hasSum)
  exact Filter.Eventually.of_forall (fun s => weighted_mode_sum_sq s w c v (fun i _ => hw i))

#print axioms weighted_mode_tsum_sq
#print axioms weighted_mode_sum_sq
end LLLCharge
