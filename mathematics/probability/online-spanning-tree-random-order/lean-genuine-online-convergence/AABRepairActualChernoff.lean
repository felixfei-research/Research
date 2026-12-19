import AABRepairPosteriorKernel
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1400000
variable {E : Type*} [Fintype E]

theorem unseenIndicator_mgf_log_two (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1) (e : E) :
    mgf (unseenIndicator t e) (genuineMarkedArrival E) (-Real.log 2) = 1-(1-t)/2 := by
  have he (u : OfferSample E) : Real.exp (-Real.log 2 * unseenIndicator t e u) =
      1-(unseenIndicator t e u)/2 := by
    unfold unseenIndicator
    split
    · rw [mul_one,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    · simp
  have hi : Integrable (unseenIndicator t e) (genuineMarkedArrival E) :=
    Integrable.of_bound (unseenIndicator_measurable t e).aestronglyMeasurable 1
      (ae_of_all _ fun u => by unfold unseenIndicator; split <;> norm_num)
  unfold mgf
  simp_rw [he]
  rw [integral_sub (integrable_const 1) (hi.div_const 2),integral_const,integral_div,
    unseenIndicator_mean t e ht h1]
  simp

theorem actual_unseen_count_multiplicative_lower_tail (t : ℝ) (ht : 0 ≤ t) (h1 : t ≤ 1)
    (L : Finset E) :
    (genuineMarkedArrival E).real {u | unseenCount t L u < (1-t)*L.card/2} ≤
      Real.exp (-(1-t)*L.card/8) := by
  let μ := genuineMarkedArrival E
  let tau : ℝ := -Real.log 2
  have hTau : tau ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have hX := unseenIndicator_independent (E:=E) t
  have hMeas : Measurable (unseenCount t L) := Finset.measurable_sum _ (fun e _ => unseenIndicator_measurable t e)
  have hX0 (u : OfferSample E) : 0 ≤ unseenCount t L u := by
    unfold unseenCount
    apply Finset.sum_nonneg
    intro e _
    unfold unseenIndicator
    split <;> norm_num
  have hInt : Integrable (fun u => Real.exp (tau * unseenCount t L u)) μ :=
    Integrable.of_bound (hMeas.const_mul tau).exp.aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hTau (hX0 u)))
  have hTail := measure_le_le_exp_mul_mgf (X:=unseenCount t L) ((1-t)*L.card/2) hTau hInt
  have hmgf : mgf (unseenCount t L) μ tau = (1-(1-t)/2)^L.card := by
    have hs : unseenCount t L = ∑ e ∈ L, unseenIndicator t e := by
      funext u
      simp [unseenCount,Finset.sum_apply]
    rw [hs,hX.mgf_sum (unseenIndicator_measurable t)]
    calc
      _ = ∏ _ ∈ L, (1-(1-t)/2) :=
        Finset.prod_congr rfl (fun e _ => unseenIndicator_mgf_log_two t ht h1 e)
      _ = _ := by simp
  have ha : 0 ≤ 1-(1-t)/2 := by linarith
  have hb : 1-(1-t)/2 ≤ Real.exp (-(1-t)/2) := by
    have H := Real.add_one_le_exp (-(1-t)/2)
    linarith only [H]
  have hlog : Real.log 2 ≤ 3/4 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hpc : 0 ≤ (1-t)*(L.card:ℝ)/2 := div_nonneg (mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _)) (by norm_num)
  calc
    μ.real {u | unseenCount t L u < (1-t)*L.card/2} ≤ μ.real {u | unseenCount t L u ≤ (1-t)*L.card/2} :=
      measureReal_mono (fun u hu => by
        change unseenCount t L u < (1-t)*L.card/2 at hu
        change unseenCount t L u ≤ (1-t)*L.card/2
        exact hu.le)
    _ ≤ Real.exp (-tau*((1-t)*L.card/2))*mgf (unseenCount t L) μ tau := hTail
    _ ≤ Real.exp (-tau*((1-t)*L.card/2)) * (Real.exp (-(1-t)/2))^L.card := by
      rw [hmgf]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(1-t)*L.card/8) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      have hH := mul_le_mul_of_nonneg_right hlog hpc
      dsimp [tau]
      nlinarith only [hH]

#print axioms actual_unseen_count_multiplicative_lower_tail
