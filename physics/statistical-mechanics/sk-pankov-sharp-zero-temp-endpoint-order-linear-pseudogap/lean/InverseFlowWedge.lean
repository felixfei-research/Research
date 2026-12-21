import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SKPankov

/-- Concavity of the Parisi magnetization gives the far-origin Jacobian
bound without importing a Gaussian derivative-tail estimate. -/
theorem positive_halfline_derivative_le_inv {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    (h0 : f 0 = 0) (hOne : ∀ y, f y ≤ 1) {y : ℝ}
    (hy : 0 < y) (hd : DifferentiableAt ℝ f y) :
    deriv f y ≤ y⁻¹ := by
  have hLeft : (0 : ℝ) ∈ Ici 0 := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hRight : y ∈ Ici (0 : ℝ) := by
    change (0 : ℝ) ≤ y
    exact hy.le
  have h := hf.deriv_le_slope hLeft hRight hy hd
  simp only [slope_def_field, h0, sub_zero] at h
  exact h.trans (by simpa only [one_div] using div_le_div_of_nonneg_right (hOne y) hy.le)

/-- The true inverse trajectory's displacement relative to its reversed
Brownian increment is controlled by the integrated drift envelope. -/
theorem inverse_displacement_bound {Ω : Type*} {s t x : ℝ} (hst : s ≤ t)
    (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (Y W : Ω → ℝ → ℝ)
    (hγ : ∀ r ∈ Icc s t, 0 ≤ γ r)
    (hInt : ∀ r ∈ Icc s t, IntervalIntegrable γ volume r t)
    (hBudget : (∫ r in s..t, γ r) ≤ x/8)
    (hm : ∀ r ∈ Icc s t, ∀ y, |m r y| ≤ 1)
    {ω : Ω}
    (hPath : ∀ r ∈ Icc s t, Y ω r = x - (W ω t - W ω r) -
      ∫ v in r..t, γ v * m v (Y ω v)) :
    ∀ r ∈ Icc s t, |Y ω r - (x - (W ω t - W ω r))| ≤ x/8 := by
  intro r hr
  have hShift : Y ω r - (x - (W ω t - W ω r)) =
      -(∫ v in r..t, γ v * m v (Y ω v)) := by rw [hPath r hr]; ring
  rw [hShift, abs_neg, ← Real.norm_eq_abs]
  have hDom : ‖∫ v in r..t, γ v * m v (Y ω v)‖ ≤ ∫ v in r..t, γ v := by
    apply intervalIntegral.norm_integral_le_of_norm_le hr.2 _ (hInt r hr)
    exact Eventually.of_forall (fun v hv => by
      have hvI : v ∈ Icc s t := ⟨hr.1.trans hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hγ v hvI)]
      exact mul_le_of_le_one_right (hγ v hvI) (hm v hvI _))
  have hInst : 0 ≤ᵐ[volume.restrict (Ioc s t)] γ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun v hv => hγ v (Ioc_subset_Icc_self hv))
  exact hDom.trans ((intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl hInst
    (hInt s ⟨le_rfl,hst⟩)).trans hBudget)

theorem path_in_positive_strip_on_good_event {Ω : Type*}
    {x s t : ℝ} (Y W : Ω → ℝ → ℝ) {ω : Ω}
    (hPath : ∀ r ∈ Icc s t, |Y ω r - (x - (W ω t - W ω r))| ≤ x/8)
    (hOsc : ∀ r ∈ Icc s t, |W ω t - W ω r| ≤ x/8) :
    ∀ r ∈ Icc s t, 3*x/4 ≤ Y ω r ∧ Y ω r ≤ 5*x/4 := by
  intro r hr
  have h₁ := abs_le.mp (hPath r hr)
  have h₂ := abs_le.mp (hOsc r hr)
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

/-- On the good event the integrated inverse Jacobian exponent is at
most 1/6, via m'(y) ≤ 1/y and the true drift budget. -/
theorem inverse_jacobian_exponent_le_one_sixth {Ω : Type*}
    {x s t : ℝ} (hx : 0 < x) (hst : s ≤ t)
    (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (Y : Ω → ℝ → ℝ)
    (hγ : ∀ r ∈ Icc s t, 0 ≤ γ r)
    (hInt : IntervalIntegrable γ volume s t)
    (hBudget : (∫ r in s..t, γ r) ≤ x/8)
    (hc : ∀ r ∈ Icc s t, ConcaveOn ℝ (Ici 0) (m r))
    (h0 : ∀ r ∈ Icc s t, m r 0 = 0)
    (hOne : ∀ r ∈ Icc s t, ∀ y, m r y ≤ 1)
    (hd : ∀ r ∈ Icc s t, ∀ y, DifferentiableAt ℝ (m r) y)
    {ω : Ω} (hPos : ∀ r ∈ Icc s t, 3*x/4 ≤ Y ω r)
    (hJac : IntervalIntegrable (fun r => γ r * deriv (m r) (Y ω r)) volume s t) :
    (∫ r in s..t, γ r * deriv (m r) (Y ω r)) ≤ 1/6 := by
  let c : ℝ := (3*x/4)⁻¹
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hP (r : ℝ) (hr : r ∈ Icc s t) : γ r * deriv (m r) (Y ω r) ≤ c * γ r := by
    have yPos : 0 < Y ω r := (show 0 < 3*x/4 by positivity).trans_le (hPos r hr)
    have hD := positive_halfline_derivative_le_inv (hc r hr) (h0 r hr)
      (hOne r hr) yPos (hd r hr _)
    calc
      _ ≤ γ r * (Y ω r)⁻¹ := mul_le_mul_of_nonneg_left hD (hγ r hr)
      _ ≤ γ r * c := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (hPos r hr)) (hγ r hr)
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫ r in s..t, c * γ r :=
      intervalIntegral.integral_mono_on hst hJac (hInt.const_mul c) hP
    _ = c * (∫ r in s..t, γ r) := intervalIntegral.integral_const_mul _ _
    _ ≤ c * (x/8) := mul_le_mul_of_nonneg_left hBudget hcpos.le
    _ = 1/6 := by
      dsimp [c]
      field_simp [hx.ne']
      ring


/-- The exact inverse-flow weighted density used in the proof. -/
noncomputable def inverseFlowDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s t : ℝ) (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ)
    (Y : Ω → ℝ → ℝ) (pₛ : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, pₛ (Y ω s) *
    ENNReal.ofReal (Real.exp (-(∫ r in s..t, γ r * deriv (m r) (Y ω r)))) ∂μ

/-- Far-side linear pseudogap wedge for the actual inverse-flow formula.

The path law and the central-scale density estimates are explicit inputs.
The lower Jacobian bound on the good event follows from the true drift
and concavity; no Jacobian bound or off-center density estimate is taken
as an input. The Gaussian increment moment and Brownian small-ball bound
are isolated probability inputs. No terminal-time convergence is asserted. -/
theorem linear_wedge_from_inverse_flow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {x s t k c C a q M : ℝ}
    (hx : 0 < x) (hk : 0 < k) (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ a)
    (hst : s ≤ t)
    (γ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (Y W : Ω → ℝ → ℝ) (pₛ : ℝ → ℝ≥0∞)
    (hγ : ∀ r ∈ Icc s t, 0 ≤ γ r)
    (hInt : ∀ r ∈ Icc s t, IntervalIntegrable γ volume r t)
    (hBudget : (∫ r in s..t, γ r) ≤ x/8)
    (hm : ∀ r ∈ Icc s t, ∀ y, |m r y| ≤ 1)
    (hConc : ∀ r ∈ Icc s t, ConcaveOn ℝ (Ici 0) (m r))
    (h0 : ∀ r ∈ Icc s t, m r 0 = 0)
    (hd : ∀ r ∈ Icc s t, ∀ y, DifferentiableAt ℝ (m r) y)
    (hd₀ : ∀ r ∈ Icc s t, ∀ y, 0 ≤ deriv (m r) y)
    (hPath : ∀ᵐ ω ∂μ, ∀ r ∈ Icc s t, Y ω r =
      x - (W ω t - W ω r) - ∫ v in r..t, γ v * m v (Y ω v))
    (hJac : ∀ᵐ ω ∂μ, IntervalIntegrable (fun r => γ r * deriv (m r) (Y ω r)) volume s t)
    (good : Set Ω) (hgMeas : MeasurableSet good)
    (_hqPositive : 0 < q) (hq : ENNReal.ofReal q ≤ μ good)
    (hGood : ∀ᵐ ω ∂μ, ω ∈ good → ∀ r ∈ Icc s t, |W ω t - W ω r| ≤ x/8)
    (hpLower : ∀ y, |y| ≤ 5*x/4 → ENNReal.ofReal (c * (k*x)) ≤ pₛ y)
    (hpUpper : ∀ y, pₛ y ≤ ENNReal.ofReal (C * (k*x) * Real.exp (a*|y|/(k*x))))
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp ((a/(k*x))*|W ω t - W ω s|)) ∂μ) ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (c * (k*x) * Real.exp (-(1 : ℝ)/6)) * ENNReal.ofReal q ≤
      inverseFlowDensity μ s t γ m Y pₛ ∧
    inverseFlowDensity μ s t γ m Y pₛ ≤
      ENNReal.ofReal (C * (k*x) * Real.exp (9*a/(8*k))) * ENNReal.ofReal M := by
  let J (ω : Ω) : ℝ := ∫ r in s..t, γ r * deriv (m r) (Y ω r)
  let I (ω : Ω) : ℝ≥0∞ := pₛ (Y ω s) * ENNReal.ofReal (Real.exp (-J ω))
  let lo : ℝ≥0∞ := ENNReal.ofReal (c * (k*x) * Real.exp (-(1 : ℝ)/6))
  let top : ℝ≥0∞ := ENNReal.ofReal (C * (k*x) * Real.exp (9*a/(8*k)))
  let E (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((a/(k*x))*|W ω t - W ω s|))
  have hLower : ∀ᵐ ω ∂μ, ω ∈ good → lo ≤ I ω := by
    filter_upwards [hPath, hJac, hGood] with ω hP hJ hG
    intro hg
    have hShift := inverse_displacement_bound hst γ m Y W hγ hInt hBudget hm hP
    have hBand := path_in_positive_strip_on_good_event Y W hShift (hG hg)
    have hB₁ : |Y ω s| ≤ 5*x/4 := by
      rcases hBand s ⟨le_rfl,hst⟩ with ⟨h₁,h₂⟩
      have hpos : 0 ≤ Y ω s := (show (0 : ℝ) ≤ 3*x/4 by positivity).trans h₁
      simpa only [abs_of_nonneg hpos] using h₂
    have hJBound : J ω ≤ 1/6 :=
      inverse_jacobian_exponent_le_one_sixth hx hst γ m Y hγ
        (hInt s ⟨le_rfl,hst⟩) hBudget hConc h0 (fun r hr y => (abs_le.mp (hm r hr y)).2)
        hd (fun r hr => (hBand r hr).1) hJ
    have hExp : Real.exp (-(1 : ℝ)/6) ≤ Real.exp (-J ω) :=
      Real.exp_le_exp.mpr (by linarith)
    change ENNReal.ofReal (c * (k*x) * Real.exp (-(1 : ℝ)/6)) ≤
      pₛ (Y ω s) * ENNReal.ofReal (Real.exp (-J ω))
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ c * (k*x) by positivity)]
    exact mul_le_mul' (hpLower _ hB₁) (ENNReal.ofReal_le_ofReal hExp)
  have hUpper : ∀ᵐ ω ∂μ, I ω ≤ top * E ω := by
    filter_upwards [hPath] with ω hP
    have hShift := inverse_displacement_bound hst γ m Y W hγ hInt hBudget hm hP
    let B := W ω t - W ω s
    have hAbs : |Y ω s| ≤ 9*x/8 + |B| := by
      calc
        _ ≤ |Y ω s - (x-B)| + |x-B| := by
          simpa only [sub_zero] using abs_sub_le (Y ω s) (x-B) 0
        _ ≤ x/8 + (|x| + |B|) := add_le_add (hShift s ⟨le_rfl,hst⟩)
          (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-B))
        _ = _ := by rw [abs_of_pos hx]; ring
    have hExponent : a*|Y ω s|/(k*x) ≤ 9*a/(8*k) + (a/(k*x))*|B| := by
      have hb : (a/(k*x))*(9*x/8) = 9*a/(8*k) := by
        field_simp [hx.ne',hk.ne']
      calc
        _ = (a/(k*x))*|Y ω s| := by ring
        _ ≤ (a/(k*x))*(9*x/8+|B|) :=
          mul_le_mul_of_nonneg_left hAbs (div_nonneg ha (mul_nonneg hk.le hx.le))
        _ = _ := by rw [mul_add,hb]
    have hJpos : 0 ≤ J ω := intervalIntegral.integral_nonneg hst
      (fun r hr => mul_nonneg (hγ r hr) (hd₀ r hr _))
    have hWeight : ENNReal.ofReal (Real.exp (-J ω)) ≤ 1 := by
      simpa only [Real.exp_zero, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (show -J ω ≤ 0 by linarith))
    change pₛ (Y ω s) * ENNReal.ofReal (Real.exp (-J ω)) ≤
      ENNReal.ofReal (C * (k*x) * Real.exp (9*a/(8*k))) *
        ENNReal.ofReal (Real.exp ((a/(k*x))*|B|))
    calc
      _ ≤ pₛ (Y ω s) * 1 := mul_le_mul_left' hWeight _
      _ = pₛ (Y ω s) := mul_one _
      _ ≤ ENNReal.ofReal (C * (k*x) * Real.exp (a*|Y ω s|/(k*x))) := hpUpper _
      _ ≤ ENNReal.ofReal (C * (k*x) * Real.exp (9*a/(8*k) + (a/(k*x))*|B|)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hExponent) (by positivity))
      _ = _ := by
        rw [Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  change lo * ENNReal.ofReal q ≤ (∫⁻ ω, I ω ∂μ) ∧
    (∫⁻ ω, I ω ∂μ) ≤ top * ENNReal.ofReal M
  constructor
  · calc
      _ ≤ lo * μ good := mul_le_mul_left' hq _
      _ = (∫⁻ _ in good, lo ∂μ) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in good, I ω ∂μ := setLIntegral_mono_ae' hgMeas hLower
      _ ≤ ∫⁻ ω, I ω ∂μ := setLIntegral_le_lintegral _ _
  · calc
      _ ≤ ∫⁻ ω, top * E ω ∂μ := lintegral_mono_ae hUpper
      _ = top * (∫⁻ ω, E ω ∂μ) :=
        lintegral_const_mul' top E (by exact ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_left' hMoment _

end SKPankov

#check SKPankov.linear_wedge_from_inverse_flow
#print axioms SKPankov.linear_wedge_from_inverse_flow
