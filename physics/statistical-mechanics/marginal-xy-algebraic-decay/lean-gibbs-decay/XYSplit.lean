import XYInteraction
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

theorem cosCorrelation_eq_re {n : ℕ} (K : Fin n → Fin n → ℝ) (x y : Fin n) :
    cosCorrelation K x y = (correlation K x y).re := by
  unfold correlation cosCorrelation
  rw [partition_eq_real, Complex.div_ofReal_re]
  congr 1
  have hi : Integrable (fun θ : Fin n → ℝ => numerator K x y (fun i => (θ i:ℂ))) (angleProduct n) := by
    apply continuous_integrable_angle
    unfold numerator boltzmann energy
    fun_prop
  change _ = RCLike.re (K := ℂ) (∫ θ : Fin n → ℝ, numerator K x y (fun i => (θ i:ℂ)) ∂angleProduct n)
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with θ
  have he : energy K (fun i => (θ i:ℂ)) = (realEnergy K θ : ℂ) := by
    unfold energy realEnergy
    push_cast
    rfl
  unfold numerator boltzmann
  change _ = (Complex.exp (I*((θ x:ℂ)-(θ y:ℂ))) * Complex.exp (energy K (fun i => (θ i:ℂ)))).re
  rw [he, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      show I*((θ x:ℂ)-(θ y:ℂ)) = ((θ x-θ y:ℝ):ℂ)*I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [mul_comm, Complex.add_re, Complex.mul_re, ← Complex.ofReal_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

def smallBoost {n : ℕ} (K : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if |a i-a j| ≤ 1 then boosted K a i j-K i j else 0

def largeBoost {n : ℕ} (K : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if |a i-a j| ≤ 1 then 0 else boosted K a i j-K i j

set_option maxHeartbeats 500000 in
theorem boost_two_stage_log {n : ℕ} (K W : Fin n → Fin n → ℝ) (a : Fin n → ℝ)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2)
    (hW : ∀ t ∈ Ioo (0:ℝ) 1, ∀ p ∈ bonds n, |a p.1-a p.2| ≤ 1 →
      cosCorrelation (lineCoupling K (smallBoost K a) t) p.1 p.2 ≤ W p.1 p.2) :
    Real.log (realPartition (boosted K a))-Real.log (realPartition K) ≤
      (∑ p ∈ bonds n, smallBoost K a p.1 p.2 * W p.1 p.2) +
      ∑ p ∈ bonds n, largeBoost K a p.1 p.2 := by
  let D := smallBoost K a
  let E := largeBoost K a
  let K' := lineCoupling K D 1
  have ha (p : Fin n × Fin n) (hp : p ∈ bonds n) :
      0 ≤ boosted K a p.1 p.2 - K p.1 p.2 := by
    unfold boosted
    have hc := Real.one_le_cosh (a p.1-a p.2)
    nlinarith [mul_nonneg (hK p hp) (sub_nonneg.mpr hc)]
  have hd : ∀ p ∈ bonds n, 0 ≤ D p.1 p.2 := by
    intro p hp
    unfold D smallBoost
    split <;> simp_all
  have he : ∀ p ∈ bonds n, 0 ≤ E p.1 p.2 := by
    intro p hp
    unfold E largeBoost
    split <;> simp_all
  have hsplit : lineCoupling K' E 1 = boosted K a := by
    funext i j
    unfold K' D E lineCoupling smallBoost largeBoost
    split <;> ring
  -- Zero increments do not need an envelope on the correlator.
  let W' : Fin n → Fin n → ℝ := fun i j => if |a i-a j| ≤ 1 then W i j else 1
  have hs := log_partition_interaction_bound K D W' hd
    (fun t ht p hp => by
      unfold W'
      split
      · exact hW t ht p hp ‹_›
      · exact cosCorrelation_le_one _ _ _)
  have hl := log_partition_interaction_bound K' E (fun _ _ => 1) he
    (fun t ht p hp => cosCorrelation_le_one _ _ _)
  have heq : (∑ p ∈ bonds n, D p.1 p.2*W' p.1 p.2) =
      ∑ p ∈ bonds n, D p.1 p.2*W p.1 p.2 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : |a p.1-a p.2| ≤ 1
    · simp only [W', if_pos h]
    · simp only [D,W',smallBoost,if_neg h,zero_mul]
  rw [heq] at hs
  simp only [hsplit,mul_one] at hl
  change _ - Real.log (realPartition K) ≤ _ + _
  linarith

#print axioms cosCorrelation_eq_re
#print axioms boost_two_stage_log
end MarginalXY
