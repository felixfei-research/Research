import XYBootstrapTwo
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter Finset
open scoped Topology
noncomputable section
namespace MarginalXY

theorem stretched_exp_summable (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c*(n:ℝ)^b)) := by
  have hh0 := (isLittleO_log_rpow_atTop hb).bound (show 0 < c/2 by positivity)
  have hh := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually hh0
  have hpn : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply hpn.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with n hlog hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : Real.log (n:ℝ) ≤ (c/2)*(n:ℝ)^b := by
    change ‖Real.log (n:ℝ)‖ ≤ (c/2)*‖(n:ℝ)^b‖ at hlog
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hnp.le b)] at hlog
    exact (le_abs_self _).trans hlog
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (Real.log (n:ℝ)*(-2)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := (Real.rpow_def_of_pos hnp _).symm

theorem summable_final_stage (A ε : ℝ) (hA : 0 ≤ A) (he : 0 ≤ ε)
    (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i) (hs : Summable F)
    (hsmall : 2*A*ε*(1+∑' i, F i) ≤ 1) (m : ℕ) :
    rotationMajor A ε F (fun _ => 1) m ≤ Real.exp (-(ε/2)*(m:ℝ)) := by
  have hc (i : ℕ) : profileCost F i ≤ 1+∑' i, F i := add_le_add_left
    (hs.sum_le_tsum _ (fun i _ => hF i)) _
  have hcost : (∑ i ∈ range m, profileCost F i) ≤ (m:ℝ)*(1+∑' i, F i) := by
    calc
      _ ≤ ∑ _i ∈ range m, (1+∑' i, F i) := sum_le_sum fun i _ => hc i
      _ = _ := by simp [mul_add]
  have h1 := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ A*ε^2)
  have h2 := mul_le_mul_of_nonneg_right hsmall he
  have h3 : A*ε^2*(1+∑' i, F i) ≤ ε/2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg m)
  unfold rotationMajor
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply Real.exp_le_exp.mpr
  linarith

#print axioms stretched_exp_summable
#print axioms summable_final_stage
end MarginalXY
