import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
namespace NishimoriOrder
open scoped BigOperators
open Filter Set

def branching (k : ℕ) : ℕ := 2^(k+12)*(k+1)^2

def length : ℕ → ℕ
  | 0 => 1
  | k+1 => branching k * length k

theorem branching_pos (k : ℕ) : 0<branching k := by unfold branching; positivity
theorem length_pos (k : ℕ) : 0<length k := by
  induction k with
  | zero => decide
  | succ k IH => exact Nat.mul_pos (branching_pos _) IH

def eta (k : ℕ) : ℝ := (2:ℝ)^(-(k:ℝ)-6 : ℝ)
def badProb (k : ℕ) := Real.exp (-10*((k:ℝ)+1)^2)
def errorFraction : ℕ → ℝ
  | 0 => 0
  | k+1 => errorFraction k + eta k

theorem eta_eq (k : ℕ) : eta k = (1/64:ℝ)*(1/2)^k := by
  unfold eta
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.rpow_natCast]
  norm_num
  rw [one_div_pow]
  ring

theorem errorFraction_exact (k : ℕ) :
    errorFraction k = (1/32:ℝ)*(1-(1/2)^k) := by
  induction k with
  | zero => simp [errorFraction]
  | succ k IH =>
    rw [errorFraction,IH,eta_eq,pow_succ]
    ring

theorem errorFraction_lt (k : ℕ) : errorFraction k < 1/32 := by
  rw [errorFraction_exact]
  have h : 0 < (1/2:ℝ)^k := by positivity
  linarith

theorem branching_log (k : ℕ) :
    Real.log (branching k : ℝ) = ((k:ℝ)+12)*Real.log 2 + 2*Real.log ((k:ℝ)+1) := by
  unfold branching
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem length_log_quadratic_lower (k : ℕ) :
    Real.log (2:ℝ)*((k:ℝ)^2/2 + (k:ℝ)*23/2) ≤ Real.log (length k : ℝ) := by
  induction k with
  | zero => norm_num [length]
  | succ k IH =>
    rw [length,Nat.cast_mul,Real.log_mul (by exact_mod_cast (branching_pos k).ne')
      (by exact_mod_cast (length_pos k).ne'),branching_log]
    push_cast
    have H := Real.log_nonneg (by linarith [show (0:ℝ)≤k by positivity] : (1:ℝ)≤(k:ℝ)+1)
    linarith only [IH, H]

theorem branching_log_upper (k : ℕ) :
    Real.log (branching k : ℝ) ≤ ((k:ℝ)+12)*Real.log 2+2*(k:ℝ) := by
  rw [branching_log]
  have H := Real.log_le_sub_one_of_pos (show 0<(k:ℝ)+1 by positivity)
  linarith

def edgeScale (α : ℝ) (k : ℕ) := (length k:ℝ)^(2-α)/(branching k:ℝ)^α

theorem edgeScale_pos (α : ℝ) (k : ℕ) : 0<edgeScale α k := by
  unfold edgeScale
  have A : 0 < (length k:ℝ) := by exact_mod_cast length_pos k
  have B : 0 < (branching k:ℝ) := by exact_mod_cast branching_pos k
  exact div_pos (Real.rpow_pos_of_pos A _) (Real.rpow_pos_of_pos B _)

def neededTailLog (k : ℕ) := 2*Real.log (branching k:ℝ)+10*((k:ℝ)+2)^2+Real.log 2

theorem neededTailLog_pos (k : ℕ) : 0<neededTailLog k := by
  unfold neededTailLog
  have A := Real.log_nonneg (by exact_mod_cast branching_pos k : (1:ℝ)≤(branching k:ℝ))
  have B : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  positivity

theorem neededTailLog_upper (k : ℕ) : neededTailLog k ≤ 20*((k:ℝ)+2)^2 := by
  unfold neededTailLog
  have H := branching_log_upper k
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have Hp := mul_le_mul_of_nonneg_left hlog (by positivity : 0≤(k:ℝ)+12)
  nlinarith only [H, Hp, hlog, sq_nonneg (k:ℝ), show (0:ℝ)≤k by positivity]

/-- Uniform finite inverse-temperature budget for the worst actual scale. -/
theorem finite_all_scales_temperature {α c : ℝ} (hα₀ : 0≤α) (hα₁ : α<2) (hc : 0<c) :
    ∃ β₀ : ℝ, 0<β₀ ∧ ∀ β≥β₀, ∀ k : ℕ, neededTailLog k ≤ c*β^2*edgeScale α k := by
  let A := (2-α)*Real.log 2/2
  let B := α*(Real.log 2+2)+2
  let C := 12*α*Real.log 2+Real.log 20+2
  have l0 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have A0 : 0<A := by unfold A; exact div_pos (mul_pos (sub_pos.mpr hα₁) l0) (by norm_num)
  have B0 : 0≤B := by unfold B; positivity
  have C0 : 0≤C := by unfold C; positivity
  have edgeLog (k : ℕ) :
      A*(k:ℝ)^2 - α*(Real.log 2+2)*(k:ℝ) - 12*α*Real.log 2 ≤ Real.log (edgeScale α k) := by
    have P : 0 < (length k:ℝ) := by exact_mod_cast length_pos k
    have Q : 0 < (branching k:ℝ) := by exact_mod_cast branching_pos k
    unfold edgeScale
    rw [Real.log_div (Real.rpow_pos_of_pos P _).ne' (Real.rpow_pos_of_pos Q _).ne',
      Real.log_rpow P,Real.log_rpow Q]
    have H := mul_le_mul_of_nonneg_left (length_log_quadratic_lower k) (show 0≤2-α by linarith)
    have J := mul_le_mul_of_nonneg_left (branching_log_upper k) hα₀
    have N : 0 ≤ (2-α)*Real.log 2*((k:ℝ)*23/2) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁.le) l0.le) (by positivity)
    unfold A
    linarith only [H,J,N]
  have tailLog (k : ℕ) :
      Real.log (neededTailLog k) ≤ Real.log 20+2*((k:ℝ)+1) := by
    have H := Real.strictMonoOn_log.monotoneOn (neededTailLog_pos k)
      (show 0<20*((k:ℝ)+2)^2 by positivity) (neededTailLog_upper k)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at H
    have J := Real.log_le_sub_one_of_pos (show 0<(k:ℝ)+2 by positivity)
    norm_num at H
    linarith
  let M := C + B^2/(4*A)
  have H (k : ℕ) : Real.log (neededTailLog k) - Real.log (edgeScale α k) ≤ M := by
    have Sq : 0 ≤ A*((k:ℝ)-B/(2*A))^2 := mul_nonneg A0.le (sq_nonneg _)
    have Eq : A*((k:ℝ)-B/(2*A))^2 = A*(k:ℝ)^2-B*(k:ℝ)+B^2/(4*A) := by
      field_simp
      <;> ring
    rw [Eq] at Sq
    have V := edgeLog k
    have W := tailLog k
    unfold M C B at *
    linarith only [Sq,V,W]
  let β₀ := Real.sqrt (Real.exp M/c)
  have hb : 0<β₀ := Real.sqrt_pos.2 (div_pos (Real.exp_pos _) hc)
  refine ⟨β₀,hb,?_⟩
  intro β hβ k
  have J := Real.exp_le_exp.mpr (H k)
  rw [Real.exp_sub,Real.exp_log (neededTailLog_pos k),Real.exp_log (edgeScale_pos α k)] at J
  have W := (div_le_iff₀ (edgeScale_pos α k)).mp J
  have Bsq := pow_le_pow_left₀ hb.le hβ 2
  have Q : c*β₀^2=Real.exp M := by
    unfold β₀
    rw [Real.sq_sqrt (div_nonneg (Real.exp_pos _).le hc.le)]
    field_simp
  calc neededTailLog k ≤ Real.exp M*edgeScale α k := W
    _ ≤ c*β^2*edgeScale α k := by
      rw [← Q]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Bsq hc.le) (edgeScale_pos α k).le

#print axioms finite_all_scales_temperature
