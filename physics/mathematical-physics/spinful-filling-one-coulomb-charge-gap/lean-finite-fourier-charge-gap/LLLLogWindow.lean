import LLLGramPhysicalRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped Topology
open Filter Asymptotics
namespace LLLCharge
noncomputable section

def logWindow (C : ℝ) (M : ℕ) : ℕ := ⌈C*Real.log (M:ℝ)⌉₊

theorem logWindow_power_le {C : ℝ} (hC : 0≤C) :
    ∀ᶠ M : ℕ in atTop, ((logWindow C M:ℝ)+18)^32 ≤ M := by
  let d : ℝ := 1/(2*(C+1))
  have hd : 0<d := by dsimp [d]; positivity
  have O := (isLittleO_log_rpow_atTop (r := 1/32) (by norm_num)).bound hd
  have P : ∀ᶠ x : ℝ in atTop, 38≤x^(1/32:ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (y := 1/32) (by norm_num))) 38
  have hT : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually O,hT.eventually P,eventually_ge_atTop (1:ℕ)] with M H1 H2 HM
  have HM' : (1:ℝ)≤M := by exact_mod_cast HM
  have hp : 0≤(M:ℝ)^(1/32:ℝ) := Real.rpow_nonneg (by positivity) _
  have hm : 0≤Real.log (M:ℝ) := Real.log_nonneg HM'
  rw [Real.norm_eq_abs, abs_of_nonneg hm, Real.norm_eq_abs, abs_of_nonneg hp] at H1
  have Hd : C*d≤1/2 := by
    dsimp [d]
    field_simp
    linarith
  have H3 := mul_le_mul_of_nonneg_left H1 hC
  have H4 := mul_le_mul_of_nonneg_right Hd hp
  have H5 := Nat.ceil_lt_add_one (mul_nonneg hC hm)
  have J : (logWindow C M:ℝ)+18 ≤ (M:ℝ)^(1/32:ℝ) := by
    unfold logWindow
    nlinarith
  have K := pow_le_pow_left₀ (show 0≤(logWindow C M:ℝ)+18 by positivity) J 32
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤M)] at K
  norm_num at K
  exact K

theorem actual_logarithmic_window_gram {C : ℝ} (hC : 0≤C) :
    ∀ᶠ M : ℕ in atTop, ∀ j l : ℕ, j<logWindow C M → l<logWindow C M →
      ∀ a L : ℝ, 0<a → a≤1 → (M:ℝ)*a=L → (M:ℝ)*a^2=2*Real.pi →
      |actual_sampled_gram M L a j l-(if j=l then 1 else 0)| ≤ fullGramConstant/(M:ℝ)^7 := by
  filter_upwards [logWindow_power_le hC,eventually_ge_atTop (3:ℕ)] with M H hM
  intro j l hj hl a L ha ha' hML hMa
  apply actual_periodized_gram_power (N := logWindow C M+16) hM _ (by omega) (by omega)
    ha ha' hML hMa
  push_cast
  convert H using 1 <;> ring

#print axioms actual_logarithmic_window_gram
end
end LLLCharge
