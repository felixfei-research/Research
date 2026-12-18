import XYFarCell
open Finset
noncomputable section
namespace MarginalXY

def harmonic (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹

lemma harmonic_bounds (i : ℕ) : 0 ≤ harmonic i ∧ harmonic i ≤ 1 := by
  unfold harmonic
  constructor
  · positivity
  · rw [inv_le_one₀ (by positivity)]
    have h : (0:ℝ) ≤ i := Nat.cast_nonneg _
    linarith

lemma harmonic_sum_log (m : ℕ) : Real.log ((m:ℝ)+1) ≤ ∑ i ∈ range m, harmonic i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hz : 0 < (m:ℝ)+1 := by positivity
    have hp : 0 < (m:ℝ)+2 := by positivity
    have he := Real.log_le_sub_one_of_pos (div_pos hp hz)
    rw [Real.log_div hp.ne' hz.ne'] at he
    have hh : ((m:ℝ)+2)/((m:ℝ)+1)-1 = harmonic m := by unfold harmonic; field_simp; ring
    rw [hh] at he
    push_cast
    rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
    linarith

lemma profileCost_le_linear (F : ℕ → ℝ) (hF : ∀ i, F i ≤ 1) (i : ℕ) :
    profileCost F i ≤ 4*((i:ℝ)+1) := by
  unfold profileCost
  have hh := sum_le_sum (s := range (i+3)) (fun j _ => hF j)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_ofNat] at hh
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem harmonic_cost (F : ℕ → ℝ) (hF : ∀ i, F i ≤ 1) (m : ℕ) :
    (∑ i ∈ range m, (harmonic i)^2 * profileCost F i) ≤
      4 * ∑ i ∈ range m, harmonic i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ harmonic i ^ 2 * (4*((i:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (profileCost_le_linear F hF i) (sq_nonneg _)
    _ = _ := by unfold harmonic; field_simp

def rotationMajor (A ε : ℝ) (F g : ℕ → ℝ) (m : ℕ) :=
  Real.exp (-ε*(∑ i ∈ range m, g i) + A*ε^2*(∑ i ∈ range m, (g i)^2*profileCost F i))

theorem harmonic_first_stage (A ε : ℝ) (hA : 0 ≤ A) (he : 0 ≤ ε) (hsmall : 8*A*ε ≤ 1)
    (F : ℕ → ℝ) (hF : ∀ i, F i ≤ 1) (m : ℕ) :
    rotationMajor A ε F harmonic m ≤ ((m:ℝ)+1)^(-ε/2) := by
  have hh := harmonic_cost F hF m
  have hsum : 0 ≤ ∑ i ∈ range m, harmonic i := sum_nonneg fun i _ => (harmonic_bounds i).1
  have hAε : 0 ≤ A*ε^2 := by positivity
  have hc := mul_le_mul_of_nonneg_left hh hAε
  have hf : A*ε^2*4 ≤ ε/2 := by
    have h := mul_le_mul_of_nonneg_right hsmall he
    nlinarith
  have hd := mul_le_mul_of_nonneg_right hf hsum
  have hlog := mul_le_mul_of_nonneg_left (harmonic_sum_log m) (show 0 ≤ ε/2 by positivity)
  unfold rotationMajor
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  linarith

#print axioms harmonic_first_stage
end MarginalXY
