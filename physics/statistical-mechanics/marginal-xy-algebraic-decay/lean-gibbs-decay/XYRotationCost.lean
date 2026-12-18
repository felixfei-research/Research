import XYSplit
open Set MeasureTheory Complex
open scoped Real
noncomputable section
namespace MarginalXY

theorem actual_rotation_cost {n : ℕ} (K W : Fin (n+1) → Fin (n+1) → ℝ)
    (a : Fin (n+1) → ℝ) (x y : Fin (n+1))
    (hK : ∀ p ∈ bonds (n+1), 0 ≤ K p.1 p.2)
    (hW : ∀ t ∈ Ioo (0:ℝ) 1, ∀ p ∈ bonds (n+1), |a p.1-a p.2| ≤ 1 →
      cosCorrelation (lineCoupling K (smallBoost K a) t) p.1 p.2 ≤ W p.1 p.2) :
    cosCorrelation K x y ≤
      Real.exp (-(a x-a y)+(∑ p ∈ bonds (n+1), smallBoost K a p.1 p.2 * W p.1 p.2) +
        ∑ p ∈ bonds (n+1), largeBoost K a p.1 p.2) := by
  have hb := boost_two_stage_log K W a hK hW
  have ht := Real.exp_le_exp.mpr (add_le_add_left hb (-(a x-a y)))
  have hZ1 := realPartition_pos (boosted K a)
  have hZ := realPartition_pos K
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hZ1, Real.exp_log hZ] at ht
  have hc : cosCorrelation K x y ≤ ‖correlation K x y‖ := by
    rw [cosCorrelation_eq_re]
    exact Complex.re_le_norm _
  exact hc.trans ((normalized_complex_rotation K x y a).trans (by
    convert ht using 2 <;> ring))

def radialStep (i : ℕ) (r : ℝ) := min 1 (max 0 (2-r/(2:ℝ)^i))

def radialShift (ε : ℝ) (m : ℕ) (g : ℕ → ℝ) (r : ℝ) :=
  ε * ∑ i ∈ Finset.range m, g i * radialStep i r

lemma radialStep_eq_one (i : ℕ) {r : ℝ} (hr : r ≤ (2:ℝ)^i) : radialStep i r = 1 := by
  unfold radialStep
  apply min_eq_left
  exact le_max_of_le_right (by have h := (div_le_one (by positivity : 0 < (2:ℝ)^i)).2 hr; linarith)

lemma radialStep_eq_zero (i : ℕ) {r : ℝ} (hr : (2:ℝ)^(i+1) ≤ r) : radialStep i r = 0 := by
  unfold radialStep
  have h : 2 ≤ r/(2:ℝ)^i := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).2
    simpa [pow_succ,mul_comm] using hr
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

theorem radial_shift_gain (ε : ℝ) (m : ℕ) (g : ℕ → ℝ) (r : ℝ)
    (hr : (2:ℝ)^m ≤ r) :
    radialShift ε m g 1-radialShift ε m g r = ε * ∑ i ∈ Finset.range m, g i := by
  have h1 : ∀ i ∈ Finset.range m, radialStep i 1=1 := fun i _ =>
    radialStep_eq_one i (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have h0 : ∀ i ∈ Finset.range m, radialStep i r=0 := fun i hi =>
    radialStep_eq_zero i ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.mem_range.mp hi)).trans hr)
  unfold radialShift
  have s1 : (∑ i ∈ Finset.range m, g i * radialStep i 1) = ∑ i ∈ Finset.range m, g i :=
    Finset.sum_congr rfl fun i hi => by rw [h1 i hi,mul_one]
  have s0 : (∑ i ∈ Finset.range m, g i * radialStep i r) = 0 := by
    calc
      _ = ∑ _i ∈ Finset.range m, (0:ℝ) := Finset.sum_congr rfl fun i hi => by rw [h0 i hi,mul_zero]
      _ = 0 := by simp
  rw [s1,s0,mul_zero,sub_zero]

#print axioms actual_rotation_cost
#print axioms radial_shift_gain
end MarginalXY
