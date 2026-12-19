import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
open Filter Set
open scoped Topology
namespace FHActual
noncomputable section

def root12 (b : ℝ) := b^(1/12:ℝ)
def sample (b : ℝ) : ℕ := ⌈Real.exp (root12 b)⌉₊

lemma root12_atTop : Tendsto root12 atTop atTop := tendsto_rpow_atTop (by norm_num)

lemma exp_sample_lower (b : ℝ) : Real.exp (root12 b) ≤ (sample b:ℝ) := Nat.le_ceil _

lemma sample_pos (b : ℝ) : 0<sample b := by exact_mod_cast (Real.exp_pos _).trans_le (exp_sample_lower b)

lemma sample_atTop : Tendsto sample atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have h := (Real.tendsto_exp_atTop.comp root12_atTop) (eventually_ge_atTop (n:ℝ))
  filter_upwards [h] with b hb
  exact_mod_cast hb.trans (exp_sample_lower b)

lemma sample_log_bounds {b : ℝ} (hb : 1≤b) :
    root12 b ≤ Real.log (sample b:ℝ) ∧ Real.log (sample b:ℝ)≤root12 b+1 := by
  have hpos := Real.exp_pos (root12 b)
  have hn : 0<(sample b:ℝ) := hpos.trans_le (exp_sample_lower b)
  constructor
  · have h := Real.log_le_log hpos (exp_sample_lower b)
    rwa [Real.log_exp] at h
  · have hr : 0≤root12 b := Real.rpow_nonneg (by linarith) _
    have hE : 1≤Real.exp (root12 b) := Real.one_le_exp hr
    have hu : (sample b:ℝ)≤2*Real.exp (root12 b) := (Nat.ceil_lt_add_one hpos.le).le.trans (by linarith)
    have hh := Real.log_le_log hn hu
    rw [Real.log_mul (by norm_num) hpos.ne',Real.log_exp] at hh
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma sample_in_matching_window {b : ℝ} (hb : 1≤b) :
    b≤(Real.log (sample b:ℝ))^12 := by
  have hr : 0≤root12 b := Real.rpow_nonneg (by linarith) _
  have he : root12 b^12=b := by
    unfold root12
    rw [← Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤b)]
    norm_num
  exact he.symm.trans_le (pow_le_pow_left₀ hr (sample_log_bounds hb).1 12)

lemma sample_scaled_small : Tendsto (fun b=>b/Real.sqrt (sample b:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12:ℝ) (1/2) (by norm_num)).comp root12_atTop
  apply squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    have hb0 : 0≤b := by linarith
    have hs : 0<Real.sqrt (Real.exp (root12 b)) := Real.sqrt_pos.2 (Real.exp_pos _)
    have hh : b/Real.sqrt (sample b:ℝ)≤b/Real.sqrt (Real.exp (root12 b)) :=
      div_le_div_of_nonneg_left hb0 hs (Real.sqrt_le_sqrt (exp_sample_lower b))
    have hr : (root12 b)^(12:ℝ)=b := by
      unfold root12
      rw [← Real.rpow_mul hb0]
      norm_num
    change _ ≤ (root12 b)^(12:ℝ)*Real.exp (-(1/2:ℝ)*root12 b)
    rw [hr]
    convert hh using 1
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    change b * Real.exp (-(1/2:ℝ)*root12 b) = b/Real.exp (root12 b*(1/2:ℝ))
    rw [show -(1/2:ℝ)*root12 b= -(root12 b*(1/2:ℝ)) by ring,Real.exp_neg]; rfl

lemma sample_separated_error : Tendsto
    (fun b=> (Real.log (sample b:ℝ))^6 / b^(2/3:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y:=(1/6:ℝ)) (by norm_num)).const_mul (2^6:ℝ)
  simp only [mul_zero] at h
  apply squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    have hb0 : 0<b := by linarith
    have hr : 1≤root12 b := by
      unfold root12
      exact Real.one_le_rpow hb (by norm_num)
    have hh := sample_log_bounds hb
    have hlog : 0≤Real.log (sample b:ℝ) := by linarith
    have hpow := pow_le_pow_left₀ hlog (show Real.log (sample b:ℝ)≤2*root12 b by linarith) 6
    apply (div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hb0.le _)).trans
    rw [mul_pow]
    have h6 : (root12 b)^6=b^(1/2:ℝ) := by
      unfold root12
      rw [← Real.rpow_natCast (b^(1/12:ℝ)) 6, ← Real.rpow_mul hb0.le]
      norm_num
    rw [h6,mul_div_assoc,← Real.rpow_sub hb0]
    norm_num
end
end FHActual
