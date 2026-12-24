import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Set
open scoped Topology ENNReal

namespace CriticalRange
namespace HLYDeterministicGaugeCosts

noncomputable section

def criticalGaugeReal (d : ℕ) (r : ℝ) : ℝ :=
  r^d * Real.log (1/r) * Real.log (Real.log (Real.log (1/r)))

/-- ENNReal extension. Positive finite diameter uses the exact formula,
not a ball-cover convention or a different logarithmic multiplier. -/
def criticalDiameterGauge (d : ℕ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (criticalGaugeReal d r.toReal)

def unitDyadicGaussianScale (H : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-H*Real.log 2*(j:ℝ))

def unitDyadicMesh (j : ℕ) : ℝ := 1/(2:ℝ)^j

private theorem unitDyadicMesh_pos (j : ℕ) : 0 < unitDyadicMesh j := by
  unfold unitDyadicMesh
  positivity

private theorem unitDyadicMesh_eq_exp (j : ℕ) :
    unitDyadicMesh j = Real.exp (-Real.log 2*(j:ℝ)) := by
  have h : Real.exp ((j:ℝ)*Real.log 2) = (2:ℝ)^j := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [show -Real.log 2*(j:ℝ) = -((j:ℝ)*Real.log 2) by ring,Real.exp_neg,h]
  simp only [unitDyadicMesh, one_div]

private theorem loglog_nonneg_mono {L U : ℝ} (hL : Real.exp 1 ≤ L) (hLU : L ≤ U) :
    0 ≤ Real.log (Real.log L) ∧ Real.log (Real.log L) ≤ Real.log (Real.log U) := by
  have hLp : 0 < L := (Real.exp_pos _).trans_le hL
  have h₁ : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1:ℝ)) hL
  exact ⟨Real.log_nonneg h₁,
    Real.log_le_log (zero_lt_one.trans_le h₁) (Real.log_le_log hLp hLU)⟩

/-- The exact diameter gauge at a fixed enlarged geometric radius,
with all logarithms positive where their monotonicity is used. -/
theorem literal_scaled_exponential_gauge_charge
    (d : ℕ) {W L : ℝ} (hW : 1 ≤ W) (hG : Real.exp 1 ≤ L-Real.log W) :
    criticalDiameterGauge d (ENNReal.ofReal (W*Real.exp (-L))) ≤
      ENNReal.ofReal (W^d*(Real.exp (-L))^d*L*Real.log (Real.log L)) := by
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hr : 0 < W*Real.exp (-L) := by positivity
  have hB : Real.log (1/(W*Real.exp (-L))) = L-Real.log W := by
    rw [Real.log_div one_ne_zero hr.ne',Real.log_mul hWp.ne' (Real.exp_pos _).ne',
      Real.log_one,Real.log_exp]
    ring
  have hLL : L-Real.log W ≤ L := sub_le_self _ (Real.log_nonneg hW)
  obtain ⟨h₀,h₁⟩ := loglog_nonneg_mono hG hLL
  have hL : 0 ≤ L := ((Real.exp_pos _).le.trans hG).trans hLL
  unfold criticalDiameterGauge criticalGaugeReal
  rw [ENNReal.toReal_ofReal hr.le,hB,mul_pow]
  apply ENNReal.ofReal_le_ofReal
  have hA : (L-Real.log W)*Real.log (Real.log (L-Real.log W)) ≤ L*Real.log (Real.log L) :=
    mul_le_mul hLL h₁ h₀ hL
  have hq : 0 ≤ W^d*(Real.exp (-L))^d := by positivity
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hA hq)

/-- Near-zero gauge with a coarse upper bound by the square of its
positive first logarithm. Used only for residual full dyadic cells. -/
theorem literal_gauge_charge_log_squared (d : ℕ) {r : ℝ} (hr : 0 < r)
    (hG : Real.exp 1 ≤ Real.log (1/r)) :
    criticalDiameterGauge d (ENNReal.ofReal r) ≤
      ENNReal.ofReal (r^d*(Real.log (1/r))^2) := by
  let L := Real.log (1/r)
  have hL : 0 < L := (Real.exp_pos _).trans_le hG
  have hLog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1:ℝ)) hG
  have hLL : Real.log (Real.log L) ≤ L := by
    have ha := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hLog)
    have hb := Real.log_le_sub_one_of_pos hL
    linarith only [ha,hb]
  unfold criticalDiameterGauge criticalGaugeReal
  rw [ENNReal.toReal_ofReal hr.le]
  apply ENNReal.ofReal_le_ofReal
  change r^d*L*Real.log (Real.log L) ≤ r^d*L^2
  rw [pow_two L,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hLL (by positivity)

/-- The integer power cancels at the exact critical dimension. The
remaining cost per unit full-cell volume is at most polynomial. -/
theorem literal_dyadic_residual_diameter_charge
    (N d j : ℕ) {H C : ℝ} (hH : 0 < H) (hC : 1 ≤ C)
    (hDim : H*(d:ℝ)=(N:ℝ))
    (hG : Real.exp 1 ≤ Real.log
      (1/(2*(C*unitDyadicGaussianScale H j*((j:ℝ)+1))))) :
    criticalDiameterGauge d (ENNReal.ofReal (2*(C*unitDyadicGaussianScale H j*((j:ℝ)+1)))) ≤
      ENNReal.ofReal ((2*C)^d*(H*Real.log 2)^2*((j:ℝ)+1)^(d+2)) *
        (ENNReal.ofReal (unitDyadicMesh j))^N := by
  let u := (j:ℝ)+1
  let L := H*Real.log 2*(j:ℝ)
  let r := 2*(C*unitDyadicGaussianScale H j*u)
  let A := (2*C)^d*(H*Real.log 2)^2*u^(d+2)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hu : 1 ≤ u := by
    dsimp only [u]
    exact le_add_of_nonneg_left (show 0 ≤ (j:ℝ) by positivity)
  have hr : 0 < r := by
    dsimp only [r,unitDyadicGaussianScale,u]
    positivity
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hR : r = 2*C*Real.exp (-L)*u := by
    dsimp only [r,L,unitDyadicGaussianScale]
    rw [show -H*Real.log 2*(j:ℝ) = -(H*Real.log 2*(j:ℝ)) by ring]
    ring
  have hRD : r^d = (2*C)^d*(Real.exp (-L))^d*u^d := by rw [hR,mul_pow,mul_pow]
  have hLog : Real.log (1/r) ≤ H*Real.log 2*u := by
    have hRu : 0 < u := zero_lt_one.trans_le hu
    have hLogC : 0 ≤ Real.log (2*C) := Real.log_nonneg (by linarith)
    have hLogu : 0 ≤ Real.log u := Real.log_nonneg hu
    conv_lhs => rw [Real.log_div one_ne_zero hr.ne',Real.log_one,hR,
      Real.log_mul (mul_pos (by positivity : 0 < 2*C) (Real.exp_pos _)).ne' hRu.ne',
      Real.log_mul (by positivity : 0 < 2*C).ne' (Real.exp_pos _).ne',Real.log_exp]
    have hp : 0 < H*Real.log 2 := mul_pos hH h₂
    dsimp only [L,u]
    linarith only [hLogC,hLogu,hp]
  have hPosLog : 0 ≤ Real.log (1/r) := (Real.exp_pos _).le.trans hG
  have hLogSq : (Real.log (1/r))^2 ≤ (H*Real.log 2*u)^2 :=
    pow_le_pow_left₀ hPosLog hLog _
  have hCritical : (Real.exp (-L))^d = unitDyadicMesh j^N := by
    rw [unitDyadicMesh_eq_exp,← Real.exp_nat_mul,← Real.exp_nat_mul]
    congr 1
    dsimp only [L]
    calc
      _ = -((H*(d:ℝ))*Real.log 2*(j:ℝ)) := by ring
      _ = -((N:ℝ)*Real.log 2*(j:ℝ)) := by rw [hDim]
      _ = _ := by ring
  have hAg : 0 ≤ A := by dsimp only [A,u]; positivity
  have hMesh : 0 ≤ unitDyadicMesh j := (unitDyadicMesh_pos j).le
  calc
    _ ≤ ENNReal.ofReal (r^d*(Real.log (1/r))^2) :=
      literal_gauge_charge_log_squared d hr hG
    _ ≤ ENNReal.ofReal (r^d*(H*Real.log 2*u)^2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLogSq (pow_nonneg hr.le _))
    _ = ENNReal.ofReal (A * unitDyadicMesh j^N) := by
      rw [hRD,hCritical]
      congr 1
      dsimp only [A]
      rw [pow_add u d 2]
      ring
    _ = _ := by rw [ENNReal.ofReal_mul hAg,ENNReal.ofReal_pow hMesh]

def residualDyadicLevel (H L : ℝ) : ℕ := ⌈2*L/(H*Real.log 2)⌉₊

def residualDyadicRadius (H C : ℝ) (j : ℕ) : ℝ :=
  C*unitDyadicGaussianScale H j*((j:ℝ)+1)

def residualGaugeRate (H C : ℝ) (d j : ℕ) : ℝ :=
  (2*C)^d*(H*Real.log 2)^2*((j:ℝ)+1)^(d+2)

theorem residualDyadicLevel_tendsto {H : ℝ} (hH : 0 < H) :
    Tendsto (residualDyadicLevel H) atTop atTop := by
  have h : 0 < H*Real.log 2 := mul_pos hH (Real.log_pos (by norm_num))
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (((m:ℝ)*(H*Real.log 2))/2)] with L hL
  have hm : (m:ℝ) ≤ 2*L/(H*Real.log 2) :=
    (le_div_iff₀ h).2 (by linarith)
  dsimp only [residualDyadicLevel]
  exact_mod_cast hm.trans (Nat.le_ceil _)

/-- For the residual mesh, ceil(2L/(H log 2)) achieves exp(−L) radius,
while its gauge weight per full parameter cell grows only with L^(d+2).
The bad fraction decays by L^(d+3), leaving a deterministic fixed budget. -/
theorem residualDyadic_eventual_radius_and_budget
    (d : ℕ) {H C : ℝ} (hH : 0 < H) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ L : ℝ in atTop,
        let j := residualDyadicLevel H L
        1 ≤ L ∧ residualDyadicRadius H C j ≤ Real.exp (-L) ∧
          Real.exp 1 ≤ Real.log (1/(2*residualDyadicRadius H C j)) ∧
          residualGaugeRate H C d j ≤ A*L^(d+2) := by
  let h := H*Real.log 2
  have hh : 0 < h := mul_pos hH (Real.log_pos (by norm_num))
  let B := 2/h+2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let A := (2*C)^d*h^2*B^(d+2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  have hLimit : Tendsto (fun L : ℝ => (C*B)*(L*Real.exp (-L))) atTop (𝓝 0) := by
    simpa only [pow_one,mul_zero] using
      (tendsto_const_nhds (x:=C*B)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  filter_upwards [hLimit.eventually (Iio_mem_nhds (one_pos : (0:ℝ)<1)),
      eventually_ge_atTop (max 1 (Real.exp 1+Real.log 2))] with L hP hL
  intro j
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hL₂ : Real.exp 1+Real.log 2 ≤ L := (le_max_right _ _).trans hL
  have hCeil₀ : 2*L/h ≤ (j:ℝ) := Nat.le_ceil _
  have hCeil₁ : (j:ℝ) < 2*L/h+1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L/h)
  have hJ : (j:ℝ)+1 ≤ B*L := by
    have hTwo : (2:ℝ) ≤ 2*L := by linarith
    dsimp only [B]
    rw [add_mul,div_mul_eq_mul_div]
    linarith only [hCeil₁,hTwo]
  have hHj : 2*L ≤ h*(j:ℝ) := by
    have h := (div_le_iff₀ hh).1 hCeil₀
    simpa only [mul_comm] using h
  have hCL : C*(B*L) ≤ Real.exp L := by
    have hM : (C*B)*(L*Real.exp (-L)) < 1 := hP
    rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv] at hM
    have h := div_lt_iff₀ (Real.exp_pos L) |>.1 hM
    simpa only [mul_assoc,one_mul] using h.le
  have hrP : 0 < residualDyadicRadius H C j := by
    dsimp only [residualDyadicRadius,unitDyadicGaussianScale]
    positivity
  have hRad : residualDyadicRadius H C j ≤ Real.exp (-L) := by
    calc
      _ = (C*((j:ℝ)+1))*Real.exp (-h*(j:ℝ)) := by
        unfold residualDyadicRadius unitDyadicGaussianScale
        dsimp only [h]
        rw [neg_mul]
        ring
      _ ≤ (C*(B*L))*Real.exp (-(2*L)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hJ hC₀.le)
          (Real.exp_le_exp.mpr (by linarith only [hHj])) (Real.exp_nonneg _) (by positivity)
      _ ≤ Real.exp L * Real.exp (-(2*L)) :=
        mul_le_mul_of_nonneg_right hCL (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hLog : Real.exp 1 ≤ Real.log (1/(2*residualDyadicRadius H C j)) := by
    have h₂R : 2*residualDyadicRadius H C j ≤ 2*Real.exp (-L) :=
      mul_le_mul_of_nonneg_left hRad (by norm_num)
    have hLogs := Real.log_le_log (show 0 < 2*residualDyadicRadius H C j by positivity) h₂R
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at hLogs
    rw [Real.log_div one_ne_zero (show (2*residualDyadicRadius H C j) ≠ 0 by positivity),Real.log_one]
    linarith only [hL₂,hLogs]
  have hG : residualGaugeRate H C d j ≤ A*L^(d+2) := by
    have hPow := pow_le_pow_left₀ (show 0 ≤ (j:ℝ)+1 by positivity) hJ (d+2)
    calc
      _ ≤ (2*C)^d*h^2*(B*L)^(d+2) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = _ := by rw [mul_pow]; dsimp only [A]; ring
  exact ⟨hL₁,hRad,hLog,hG⟩

def hlyOuterScale (J k : ℕ) : ℕ := 2^(J*(2:ℕ)^k)

def hlyCoarseBadFraction (M : ℕ) : ℝ := Real.exp (-(M:ℝ))
def hlyFineBadFraction (d M : ℕ) (ζ : ℝ) : ℝ :=
  Real.exp (-(2*((d:ℝ)+3)*Real.log ζ)*(M:ℝ)^5)

def hlyOriginalScaleLog (ζ : ℝ) (i : ℕ) : ℝ := ζ^i
def hlyOriginalScaleRadius (ζ : ℝ) (i : ℕ) : ℝ := Real.exp (-(hlyOriginalScaleLog ζ i))
def hlyLastScaleLog (ζ : ℝ) (M : ℕ) : ℝ := ζ^(2*M^5)

def hlyOriginalWindowThreshold (d : ℕ) (H a ζ β : ℝ) (i m : ℕ) : ℝ :=
  (a*(2:ℝ)^m*((1/H-β)*(hlyOriginalScaleLog ζ i))*(hlyOriginalScaleRadius ζ i)^d/8)/2

theorem hlyOuterFirstScaleLog_tendsto {ζ : ℝ} {J : ℕ} (hζ : 1 < ζ)
    (hM : ∀ k, k ≤ hlyOuterScale J k) :
    Tendsto (fun k => hlyOriginalScaleLog ζ (hlyOuterScale J k)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hζ).comp (tendsto_atTop_mono hM tendsto_id)

theorem hly_scale_loglog_bound {ζ : ℝ} (hζ : 1 < ζ) (J k i : ℕ)
    (hi₀ : 0 < i) (hi : i ≤ 2*(hlyOuterScale J k)^5) :
    Real.log (Real.log (hlyOriginalScaleLog ζ i)) ≤
      (Real.log 2+max (Real.log (Real.log ζ)) 0+
          5*(J:ℝ)*Real.log 2)*((2:ℝ)^k) := by
  have hlogζ : 0 < Real.log ζ := Real.log_pos hζ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀ : (0:ℝ) < hlyOuterScale J k := by dsimp only [hlyOuterScale]; positivity
  have hZ : 0 < ζ := zero_lt_one.trans hζ
  have hiR : (i:ℝ) ≤ 2*(hlyOuterScale J k:ℝ)^5 := by exact_mod_cast hi
  have hI := Real.log_le_log (Nat.cast_pos.mpr hi₀) hiR
  have hMlog : Real.log (hlyOuterScale J k:ℝ) =
      (J:ℝ)*(2:ℝ)^k*Real.log 2 := by
    simp only [hlyOuterScale,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul]
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0)
    (pow_pos hM₀ (5:ℕ)).ne',Real.log_pow,hMlog] at hI
  dsimp only [hlyOriginalScaleLog]
  rw [Real.log_pow,Real.log_mul (Nat.cast_pos.mpr hi₀).ne' hlogζ.ne']
  have hU : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hC₀ : 0 ≤ Real.log 2+max (Real.log (Real.log ζ)) 0 :=
    add_nonneg hlog2.le (le_max_right _ _)
  have hC := mul_le_mul_of_nonneg_left hU hC₀
  have hMax : Real.log (Real.log ζ) ≤ max (Real.log (Real.log ζ)) 0 := le_max_left _ _
  have hI' : Real.log (i:ℝ) ≤ Real.log 2+5*((J:ℝ)*(2:ℝ)^k*Real.log 2) := by
    simpa only [Nat.cast_ofNat] using hI
  have hC' : Real.log 2+max (Real.log (Real.log ζ)) 0 ≤
      (Real.log 2+max (Real.log (Real.log ζ)) 0)*(2:ℝ)^k := by
    simpa only [mul_one] using hC
  calc
    _ ≤ (Real.log 2+5*((J:ℝ)*(2:ℝ)^k*Real.log 2))+
        max (Real.log (Real.log ζ)) 0 := add_le_add hI' hMax
    _ = (Real.log 2+max (Real.log (Real.log ζ)) 0)+
        5*(J:ℝ)*Real.log 2*(2:ℝ)^k := by ring
    _ ≤ (Real.log 2+max (Real.log (Real.log ζ)) 0)*(2:ℝ)^k+
        5*(J:ℝ)*Real.log 2*(2:ℝ)^k := add_le_add_right hC' _
    _ = _ := by ring

/-- Coarse uses m=k to pay a bounded cost per unit charged volume.
Fine uses m=0 and pays only a factor 2^k, absorbed by coarse bad mass.
The actual normalization is the precise continuum aperture threshold. -/
theorem hly_window_cost_per_charge
    (d : ℕ) {H a ζ β W : ℝ} {J : ℕ}
    (ha : 0 < a) (hζ : 1 < ζ) (hβ : β < 1/H) (hW : 1 ≤ W)
    (hM : ∀ k, k ≤ hlyOuterScale J k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ i m : ℕ,
      hlyOuterScale J k ≤ i → i ≤ 2*(hlyOuterScale J k)^5 →
      criticalDiameterGauge d (ENNReal.ofReal (W*hlyOriginalScaleRadius ζ i)) ≤
        ENNReal.ofReal (C*((2:ℝ)^k/(2:ℝ)^m))*
          ENNReal.ofReal (hlyOriginalWindowThreshold d H a ζ β i m) := by
  let Q := Real.log 2+max (Real.log (Real.log ζ)) 0+5*(J:ℝ)*Real.log 2
  have hQ : 0 ≤ Q := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm : 0 ≤ max (Real.log (Real.log ζ)) 0 := le_max_right _ _
    dsimp only [Q]
    positivity
  have hΔ : 0 < 1/H-β := sub_pos.mpr hβ
  have hWp : 0 < W := zero_lt_one.trans_le hW
  let C := 16*W^d*Q/(a*(1/H-β))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  have hLL := hlyOuterFirstScaleLog_tendsto hζ hM
  filter_upwards [hLL.eventually_ge_atTop (Real.exp 1+Real.log W)] with k hL
  intro i m hi₁ hi₂
  let L := hlyOriginalScaleLog ζ i
  let r := hlyOriginalScaleRadius ζ i
  have hi₀ : 0 < i := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hi₁
  have hLP : 0 < L := pow_pos (zero_lt_one.trans hζ) _
  have hRP : 0 < r := Real.exp_pos _
  have hLL' : Real.exp 1 ≤ L-Real.log W := by
    have hp : hlyOriginalScaleLog ζ (hlyOuterScale J k) ≤ L :=
      pow_le_pow_right₀ hζ.le hi₁
    linarith only [hL,hp]
  have hQ' : Real.log (Real.log L) ≤ Q*(2:ℝ)^k := hly_scale_loglog_bound hζ J k i hi₀ hi₂
  have hLG := literal_scaled_exponential_gauge_charge d hW hLL'
  have hN : 0 ≤ C*((2:ℝ)^k/(2:ℝ)^m) := by positivity
  calc
    _ ≤ ENNReal.ofReal (W^d*r^d*L*Real.log (Real.log L)) := hLG
    _ ≤ ENNReal.ofReal (W^d*r^d*L*(Q*(2:ℝ)^k)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ' (by positivity))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hN]
      congr 1
      change W^d*r^d*L*(Q*(2:ℝ)^k) =
        C*((2:ℝ)^k/(2:ℝ)^m)*((a*(2:ℝ)^m*((1/H-β)*L)*r^d/8)/2)
      dsimp only [C]
      field_simp [ha.ne',hΔ.ne', (pow_pos (by norm_num : (0:ℝ)<2) m).ne'] <;> ring

/-- The fine bad-volume fraction is exactly the reciprocal power of
the latest log-radius; the residual budget must use the same scale. -/
theorem hly_fine_bad_fraction_exact_power (d M : ℕ) {ζ : ℝ} (hζ : 1 < ζ) :
    hlyFineBadFraction d M ζ = 1/(hlyLastScaleLog ζ M)^(d+3) := by
  let L := hlyLastScaleLog ζ M
  have hLp : 0 < L := pow_pos (zero_lt_one.trans hζ) _
  have hLogL : Real.log L = (2*(M:ℝ)^5)*Real.log ζ := by
    dsimp only [L,hlyLastScaleLog]
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow] <;> norm_num
  have hPow : L^(d+3) = Real.exp (((d:ℝ)+3)*((2*(M:ℝ)^5)*Real.log ζ)) := by
    calc
      L^(d+3) = (Real.exp (Real.log L))^(d+3) := by rw [Real.exp_log hLp]
      _ = _ := by
        rw [← Real.exp_nat_mul, hLogL, Nat.cast_add] <;> norm_num
  change _ = 1/L^(d+3)
  rw [hPow, one_div, ← Real.exp_neg]
  unfold hlyFineBadFraction
  congr 1 <;> ring

/-- The actual geometric window radii and aperture masses satisfy
the coarse and fine gauge-price bounds. Coarse moment `m=k` pays a
constant; fine moment zero pays `2^k`, absorbed by the coarse-bad
fraction. The exact admissible fine-bad fraction then pays the
residual mesh price without changing to a radius gauge. -/
theorem hly_three_geometric_gauge_budgets
    (d : ℕ) {H a ζ β χ C : ℝ} {J : ℕ}
    (hH : 0 < H) (ha : 0 < a) (hζ : 1 < ζ) (hβ : β < 1/H)
    (hχ : 1 ≤ χ) (hC : 1 ≤ C) (hJ : 0 < J) :
    ∃ Cc Cf A : ℝ, 0 ≤ Cc ∧ 0 ≤ Cf ∧ 0 ≤ A ∧
      ∀ᶠ k : ℕ in atTop,
        let M := hlyOuterScale J k
        let L := hlyLastScaleLog ζ M
        let j := residualDyadicLevel H L
        (∀ i : ℕ, M ≤ i → i ≤ 2*M^5 →
          criticalDiameterGauge d (ENNReal.ofReal (12*χ*hlyOriginalScaleRadius ζ i)) ≤
            ENNReal.ofReal Cc * ENNReal.ofReal (hlyOriginalWindowThreshold d H a ζ β i k)) ∧
        (∀ i : ℕ, M ≤ i → i ≤ 2*M^5 →
          criticalDiameterGauge d (ENNReal.ofReal (8*χ*hlyOriginalScaleRadius ζ i)) ≤
            ENNReal.ofReal (Cf*(2:ℝ)^k) * ENNReal.ofReal (hlyOriginalWindowThreshold d H a ζ β i 0)) ∧
        (2:ℝ)^k*hlyCoarseBadFraction M ≤ 1 ∧
        (1 ≤ L ∧ residualDyadicRadius H C j ≤ Real.exp (-L) ∧
          Real.exp 1 ≤ Real.log (1/(2*residualDyadicRadius H C j))) ∧
        residualGaugeRate H C d j * hlyFineBadFraction d M ζ ≤ A := by
  have hMk (k : ℕ) : (2:ℕ)^k ≤ hlyOuterScale J k := by
    have h : k ≤ (2:ℕ)^k := (Nat.lt_two_pow_self (n:=k)).le
    have h' : (2:ℕ)^k ≤ J*(2:ℕ)^k := by
      simpa only [one_mul] using Nat.mul_le_mul_right ((2:ℕ)^k) (show 1 ≤ J from hJ)
    exact Nat.pow_le_pow_of_le (by decide) (h.trans h')
  have hMk' (k : ℕ) : k ≤ hlyOuterScale J k :=
    (Nat.lt_two_pow_self (n:=k)).le.trans (hMk k)
  obtain ⟨Cc,hCc,hGc⟩ := hly_window_cost_per_charge d ha hζ hβ (show 1 ≤ 12*χ by linarith) hMk'
  obtain ⟨Cf,hCf,hGf⟩ := hly_window_cost_per_charge d ha hζ hβ (show 1 ≤ 8*χ by linarith) hMk'
  obtain ⟨A,hA,hRes⟩ := residualDyadic_eventual_radius_and_budget d hH hC
  have hLast : Tendsto (fun k : ℕ => hlyLastScaleLog ζ (hlyOuterScale J k)) atTop atTop := by
    have hIx : Tendsto (fun k : ℕ => 2*(hlyOuterScale J k)^5) atTop atTop := by
      apply tendsto_atTop_mono _ tendsto_id
      intro k
      have hP : hlyOuterScale J k ≤ (hlyOuterScale J k)^5 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ hlyOuterScale J k from Nat.one_le_two_pow)
          (by decide : (1:ℕ) ≤ 5)
      have h2 : (hlyOuterScale J k)^5 ≤ 2*(hlyOuterScale J k)^5 := by
        rw [two_mul]
        exact Nat.le_add_right _ _
      exact ((hMk' k).trans hP).trans h2
    exact (tendsto_pow_atTop_atTop_of_one_lt hζ).comp hIx
  refine ⟨Cc,Cf,A,hCc,hCf,hA,?_⟩
  filter_upwards [hGc,hGf,hLast.eventually hRes] with k hc hf hRes'
  intro M L j
  obtain ⟨hL₁,hRad,hLog,hR⟩ := hRes'
  refine ⟨?_,?_,?_,⟨hL₁,hRad,hLog⟩,?_⟩
  · intro i hi hi'
    have h := hc i k hi hi'
    simpa only [div_self (pow_pos (by norm_num : (0:ℝ) < 2) k).ne', mul_one] using h
  · intro i hi hi'
    have h := hf i 0 hi hi'
    simpa only [pow_zero, div_one] using h
  · unfold hlyCoarseBadFraction
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h : (2:ℝ)^k ≤ (M:ℝ) := by exact_mod_cast hMk k
    exact h.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  · rw [hly_fine_bad_fraction_exact_power d M hζ]
    have hLP : 0 < L := zero_lt_one.trans_le hL₁
    refine (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ 1/L^(d+3))).trans ?_
    change (A*L^(d+2))*(1/L^(d+3)) ≤ A
    have he : (A*L^(d+2))*(1/L^(d+3)) = A/L := by
      rw [show d+3=(d+2)+1 by rfl,pow_succ]
      field_simp [hLP.ne', (pow_pos hLP (d+2)).ne'] <;> ring
    rw [he]
    exact div_le_self hA hL₁

end
end HLYDeterministicGaugeCosts
end CriticalRange

#print axioms CriticalRange.HLYDeterministicGaugeCosts.literal_dyadic_residual_diameter_charge
#print axioms CriticalRange.HLYDeterministicGaugeCosts.hly_three_geometric_gauge_budgets
