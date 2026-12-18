import BBMAngularScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Filter Topology
noncomputable section
namespace BBMAngular

def radialThreshold (p a K : ℝ) (L : ℝ→ℝ) (t : ℝ) : ℝ :=
  2*t + a*Real.log t + (1/p)*Real.log (L (Real.log t)) + K

theorem radial_cap_multiplier (p a C Y : ℝ) (hp : 1<p) (ha : 0<a)
    (hC : 0≤C) (hY : 0<Y) (L L' : ℝ→ℝ)
    (hL : ∀ y≥Y,0<L y) (hDeriv : ∀ y≥Y,HasDerivAt L (L' y) y)
    (hCtrl : ∀ y≥Y,|L' y|≤C*L y/y) (K : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ ρ θ : ℝ, radialThreshold p a K L t≤ρ →
      0≤θ → θ<Real.sqrt (1/t) →
      Real.exp (K-2)*t^a*(L (Real.log t))^(1/p) ≤ Real.exp (ρ*Real.cos θ-2*t) := by
  have hp0 : 0<p := by linarith
  have hLY := hL Y le_rfl
  let D := L Y / Y^C
  have hD : 0<D := div_pos hLY (Real.rpow_pos_of_pos hY _)
  let ac := a+C/p
  have hac : 0<ac := add_pos_of_pos_of_nonneg ha (div_nonneg hC hp0.le)
  let K' := Real.log D/p+K
  have hsmall : ∀ᶠ t : ℝ in atTop, |Real.log t| ≤ (1/ac)*|t| := by
    simpa [Real.norm_eq_abs] using (Real.isLittleO_log_id_atTop.bound (show 0<1/ac by positivity))
  filter_upwards [eventually_ge_atTop (max (Real.exp Y) (max 1 K')),hsmall] with t ht hs
  have ht1 : 1≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : 0<t := zero_lt_one.trans_le ht1
  have hK : K'≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hLog : Y≤Real.log t := by
    have h := Real.log_le_log (Real.exp_pos Y) ((le_max_left _ _).trans ht)
    rwa [Real.log_exp] at h
  have hLt := hL _ hLog
  have hlog0 := hY.trans_le hLog
  have hgrow := denom_growth_comparison L L' C Y hC hY hL hDeriv hCtrl Y le_rfl (Real.log t) hLog
  have hLupper : L (Real.log t)≤D*t^C := by
    have h := hgrow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : (0:ℝ)≤Real.log t/Y)
        (div_le_div_of_nonneg_right (show Real.log t≤t by linarith [Real.log_le_sub_one_of_pos ht0]) hY.le) hC) hLY.le)
    rw [Real.div_rpow ht0.le hY.le] at h
    exact h.trans_eq (by dsimp [D]; ring)
  have hlogupper := Real.log_le_log hLt hLupper
  rw [Real.log_mul hD.ne' (Real.rpow_pos_of_pos ht0 C).ne',Real.log_rpow ht0] at hlogupper
  have hrad : radialThreshold p a K L t ≤ 4*t := by
    unfold radialThreshold
    have h1 : ac*Real.log t≤t := by
      rw [abs_of_pos hlog0,abs_of_pos ht0,one_div,inv_mul_eq_div] at hs
      exact (le_div_iff₀' hac).1 hs
    have h2 := mul_le_mul_of_nonneg_left hlogupper (show 0≤1/p by positivity)
    dsimp [ac] at h1
    dsimp [K'] at hK
    linarith [show (1/p)*(Real.log D+C*Real.log t) =
      Real.log D/p+(C/p)*Real.log t by ring]
  intro ρ θ hρ hθ hθR
  have hθ2 : θ^2≤1/t := by
    have h := pow_le_pow_left₀ hθ hθR.le 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hcos : 1-1/(2*t)≤Real.cos θ := by
    have hh := Real.one_sub_sq_div_two_le_cos (x:=θ)
    have he : 1/(2*t)= (1/t)/2 := by ring
    rw [he]
    linarith
  have hW : 0≤1-1/(2*t) := by
    have he : 1/(2*t)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hlower : radialThreshold p a K L t - 2 ≤ ρ*Real.cos θ := by
    by_cases hrad0 : 0≤radialThreshold p a K L t
    · have hh := mul_le_mul hρ hcos hW (hrad0.trans hρ)
      have hu : radialThreshold p a K L t/(2*t)≤2 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      nlinarith [show radialThreshold p a K L t*(1-1/(2*t)) =
        radialThreshold p a K L t - radialThreshold p a K L t/(2*t) by ring]
    · have hr' : radialThreshold p a K L t<0 := lt_of_not_ge hrad0
      by_cases hρ0 : 0≤ρ
      · linarith [mul_nonneg hρ0 (hW.trans hcos)]
      · have hr := mul_le_mul_of_nonpos_left (Real.cos_le_one θ) (le_of_not_ge hρ0)
        linarith
  rw [Real.rpow_def_of_pos ht0,Real.rpow_def_of_pos hLt,←Real.exp_add,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold radialThreshold at hlower
  linarith [mul_comm a (Real.log t),mul_comm (1/p) (Real.log (L (Real.log t)))]

#print axioms radial_cap_multiplier
end BBMAngular
