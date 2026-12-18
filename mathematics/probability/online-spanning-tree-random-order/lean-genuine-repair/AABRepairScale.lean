import AABRepairPlan
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology
namespace AABRepair

theorem dyadic_bracket (x : ℝ) (hx : 1≤x) :
    ∃ j : ℕ, (2:ℝ)^j≤x ∧ x<2*2^j := by
  classical
  have ev := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_gt_atTop x
  have hex := ev.exists
  let k := Nat.find hex
  have hspec : x < (2:ℝ)^k := Nat.find_spec hex
  have hk : 0<k := by
    by_contra! hk
    have hzero : k=0 := by omega
    rw [hzero,pow_zero] at hspec
    exact (not_lt_of_ge hx) hspec
  refine ⟨k-1,?_,?_⟩
  · by_contra! h
    have hmin : k≤k-1 := Nat.find_min' hex h
    omega
  · rw [mul_comm,← pow_succ,show k-1+1=k by omega]
    exact hspec

theorem nat_le_dyadic (j : ℕ) : j+1≤(2:ℕ)^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

theorem fixed_reserve_dyadic {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ,
      (∀ j≤J,80*Real.log n≤decayWidth η j*n) ∧
      (∀ j<J,stagePrice n η (1/16) j≤1) ∧
      J+1≤n ∧ (2:ℝ)^J≤n ∧
      n ≤ ((2:ℝ)^J)^2 := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have nlarge : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ n := by
    exact hnat.eventually_ge_atTop 2
  have lg : ∀ᶠ n : ℕ in atTop, max 1 (choosePrice (1/16)/80) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop _
  have little := (isLittleO_log_rpow_atTop (show 0<(1/2:ℝ) by norm_num)).def
    (c := η/160) (by positivity)
  have root : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ η/160 * ‖(n:ℝ)^(1/2:ℝ)‖ :=
    hnat.eventually little
  filter_upwards [nlarge,lg,root] with n hn hlog hrt
  have hn0 : (0:ℝ)<n := by linarith
  have hlog1 : 1≤Real.log n := (le_max_left _ _).trans hlog
  have hlog0 : 0<Real.log n := by linarith
  have hsqrt : (n:ℝ)=(Real.sqrt n)^2 := (Real.sq_sqrt hn0.le).symm
  have hsqrt1 : (1:ℝ)≤Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [Real.norm_of_nonneg hlog0.le,← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hrt
  let x := η*n/(80*Real.log n)
  have hxr : 2*Real.sqrt n ≤ x := by
    apply (le_div_iff₀ (show 0<80*Real.log n by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg n)
    have he : η/160 * Real.sqrt n * Real.sqrt n = η/160 * n := by
      rw [mul_assoc,← pow_two, ← hsqrt]
    rw [he] at hm
    nlinarith only [hm]
  obtain ⟨J,hJ,hJ'⟩ := dyadic_bracket x (by linarith)
  have hpow : (2:ℝ)^J≤n := by
    refine hJ.trans ((div_le_iff₀ (show 0<80*Real.log n by positivity)).mpr ?_)
    have hL : (1:ℝ)≤80*Real.log n := by linarith
    simpa [mul_comm ((80:ℝ)*Real.log n) n] using mul_le_mul_of_nonneg_right (hη1.trans hL) hn0.le
  refine ⟨J, ?_, ?_, ?_, hpow, ?_⟩
  · intro j hj
    have hmono : (2:ℝ)^j≤2^J := pow_le_pow_right₀ (by norm_num) hj
    have hmul := (le_div_iff₀ (show 0<80*Real.log n by positivity)).mp (hmono.trans hJ)
    unfold decayWidth
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0<(2:ℝ)^j by positivity)).mpr
    nlinarith only [hmul]
  · intro j hj
    have hjj := (fun (k : ℕ) (hk : k≤J) => pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hk) j hj.le
    have hden := (le_div_iff₀ (show 0<80*Real.log n by positivity)).mp (hjj.trans hJ)
    have hp0 : 0 < (n:ℝ)*decayWidth η j := by unfold decayWidth; positivity
    have hpp : choosePrice (1/16) ≤ 80*Real.log n := by
      have hrr := (le_max_right 1 (choosePrice (1/16)/80)).trans hlog
      linarith
    unfold stagePrice
    apply (div_le_iff₀ hp0).mpr
    refine hpp.trans ?_
    unfold decayWidth
    rw [one_mul,← mul_div_assoc]
    apply (le_div_iff₀ (show 0<(2:ℝ)^j by positivity)).mpr
    nlinarith only [hden]
  · have hpow' : (2:ℕ)^J≤n := by exact_mod_cast hpow
    exact (nat_le_dyadic J).trans hpow'
  · rw [hsqrt]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt n≤(2:ℝ)^J by linarith) 2

end AABRepair
