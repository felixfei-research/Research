import CriticalRange.LiteralDiameterMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derived decay and doubling of the exact critical diameter gauge.
This eliminates the analytic gauge premises in the deterministic positive
mass bridge. The stochastic occupation density estimate remains separate. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange

noncomputable section

def criticalLogRadius : ℝ := Real.exp (-Real.exp 1)

theorem criticalLogRadius_pos : 0 < criticalLogRadius := Real.exp_pos _

theorem criticalLogRadius_lt_one : criticalLogRadius < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))

private def logRadius (r : ℝ) : ℝ := Real.log (1/r)
private def tripleLogRadius (r : ℝ) : ℝ := Real.log (Real.log (logRadius r))

private theorem exp_one_lt_logRadius {r : ℝ} (hr : 0 < r) (hs : r < criticalLogRadius) :
    Real.exp 1 < logRadius r := by
  have h := Real.log_lt_log hr hs
  change Real.log r < Real.log (Real.exp (-Real.exp 1)) at h
  rw [Real.log_exp] at h
  unfold logRadius
  rw [one_div, Real.log_inv]
  linarith only [h]

private theorem logRadius_pos {r : ℝ} (hr : 0 < r) (hs : r < criticalLogRadius) :
    0 < logRadius r :=
  (Real.exp_pos 1).trans (exp_one_lt_logRadius hr hs)

private theorem inner_logRadius_gt_one {r : ℝ} (hr : 0 < r) (hs : r < criticalLogRadius) :
    1 < Real.log (logRadius r) := by
  have h := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_logRadius hr hs)
  rw [Real.log_exp] at h
  exact h

private theorem tripleLogRadius_nonneg {r : ℝ} (hr : 0 < r) (hs : r < criticalLogRadius) :
    0 ≤ tripleLogRadius r := Real.log_nonneg (inner_logRadius_gt_one hr hs).le

/-- The literal real gauge has a doubling modulus `2^d` near zero:
both logarithmic factors decrease when radius grows on this interval. -/
theorem criticalGaugeReal_doubling (d : ℕ) {r : ℝ} (hr : 0 < r)
    (hs : r+r < criticalLogRadius) :
    criticalGaugeReal d (r+r) ≤ (2:ℝ)^d * criticalGaugeReal d r := by
  let s := r+r
  have hrr : r ≤ s := by unfold s; linarith only [hr]
  have hs₀ : 0 < s := hr.trans_le hrr
  have hrτ : r < criticalLogRadius := hrr.trans_lt hs
  have hL : logRadius s ≤ logRadius r :=
    Real.log_le_log (div_pos zero_lt_one hs₀) (one_div_le_one_div_of_le hr hrr)
  have hA : Real.log (logRadius s) ≤ Real.log (logRadius r) :=
    Real.log_le_log (logRadius_pos hs₀ hs) hL
  have hB : tripleLogRadius s ≤ tripleLogRadius r :=
    Real.log_le_log (zero_lt_one.trans (inner_logRadius_gt_one hs₀ hs)) hA
  have hLG := mul_le_mul hL hB (tripleLogRadius_nonneg hs₀ hs) (logRadius_pos hr hrτ).le
  have hP : s^d = (2:ℝ)^d*r^d := by rw [show s=2*r by unfold s; ring,mul_pow]
  change (s^d * logRadius s) * tripleLogRadius s ≤ (2:ℝ)^d*((r^d*logRadius r)*tripleLogRadius r)
  rw [hP]
  calc
    _ = ((2:ℝ)^d*r^d)*(logRadius s*tripleLogRadius s) := by ring
    _ ≤ ((2:ℝ)^d*r^d)*(logRadius r*tripleLogRadius r) :=
      mul_le_mul_of_nonneg_left hLG (by positivity)
    _ = _ := by ring

/-- Exact doubled argument in the ENNReal diameter input. -/
theorem criticalDiameterGauge_doubling (d : ℕ) {r : ℝ≥0∞} (hr : 0 < r)
    (hs : r+r < ENNReal.ofReal criticalLogRadius) :
    criticalDiameterGauge d (r+r) ≤ (2:ℝ≥0∞)^d * criticalDiameterGauge d r := by
  have hfr : r ≠ ∞ := ne_top_of_lt ((show r ≤ r+r by
    simpa only [add_zero] using add_le_add_left (zero_le r) r).trans_lt hs)
  have hr0 := ENNReal.toReal_pos hr.ne' hfr
  have hR : r.toReal + r.toReal < criticalLogRadius := by
    have htop : r+r ≠ ∞ := ne_top_of_lt hs
    have hv := (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mpr hs
    rwa [ENNReal.toReal_add hfr hfr, ENNReal.toReal_ofReal criticalLogRadius_pos.le] at hv
  unfold criticalDiameterGauge
  rw [ENNReal.toReal_add hfr hfr]
  calc
    _ ≤ ENNReal.ofReal ((2:ℝ)^d*criticalGaugeReal d r.toReal) :=
      ENNReal.ofReal_le_ofReal (criticalGaugeReal_doubling d hr0 hR)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^d),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat]

/-- For positive dimension the exact triple-log diameter charge vanishes
at zero. No monotonicity of the full extended gauge is assumed. -/
theorem criticalGaugeReal_tendsto_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (criticalGaugeReal d) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), r < criticalLogRadius :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds criticalLogRadius_pos)
  have hpair : Tendsto (fun r : ℝ => Real.log r * Real.sqrt r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := (1/2:ℝ)) (by norm_num))
  have hSq : Tendsto (fun r : ℝ => (Real.log r * Real.sqrt r)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hpair.pow 2
  refine squeeze_zero' ?_ ?_ hSq
  · filter_upwards [hp,hs] with r hr hsmall
    change 0 ≤ (r^d * logRadius r) * tripleLogRadius r
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.le _) (logRadius_pos hr hsmall).le)
      (tripleLogRadius_nonneg hr hsmall)
  · filter_upwards [hp,hs] with r hr hsmall
    let L := logRadius r
    have hL : 0 < L := logRadius_pos hr hsmall
    have hJ : 0 < Real.log L := zero_lt_one.trans (inner_logRadius_gt_one hr hsmall)
    have hbound : tripleLogRadius r ≤ L := by
      change Real.log (Real.log L) ≤ L
      linarith only [Real.log_le_sub_one_of_pos hJ, Real.log_le_sub_one_of_pos hL]
    have hpow : r^d ≤ r := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) hr.le (hsmall.trans criticalLogRadius_lt_one).le) hr.le
    change (r^d*L)*tripleLogRadius r ≤ _
    calc
      _ ≤ (r^d*L)*L := mul_le_mul_of_nonneg_left hbound (mul_nonneg (pow_nonneg hr.le _) hL.le)
      _ = r^d * L^2 := by ring
      _ ≤ r * L^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = _ := by
        unfold L logRadius
        rw [one_div, Real.log_inv, neg_sq, mul_pow, Real.sq_sqrt hr.le, mul_comm]

/-- ENNReal decay at right zero, using the real gauge at every positive
finite radius and continuity of the coercions. -/
theorem criticalDiameterGauge_tendsto_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (criticalDiameterGauge d) (𝓝[>] (0:ℝ≥0∞)) (𝓝 0) := by
  have ha : ContinuousAt ENNReal.toReal (0:ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
  have hlim : Tendsto ENNReal.toReal (𝓝[>] (0:ℝ≥0∞)) (𝓝 (0:ℝ)) := by
    simpa only [ENNReal.toReal_zero] using ha.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ≥0∞), 0 < r := self_mem_nhdsWithin
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ≥0∞), r < ∞ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ≥0∞) < ∞ by simp))
  have hlim' : Tendsto ENNReal.toReal (𝓝[>] (0:ℝ≥0∞)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hlim,?_⟩
    filter_upwards [h₁,h₂] with r h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne
  simpa only [criticalDiameterGauge, Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal ((criticalGaugeReal_tendsto_zero hd).comp hlim')

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Only the genuine occupation input remains: if E has at least half
of a normalized occupation mass and actual all-small ball control, the
literal critical diameter measure of its enclosing range has a positive
lower bound with deterministic `C` and dimension. The radius may be
sample-dependent; it does not enter the displayed lower bound. -/
theorem literal_critical_half_mass_lower
    (μ : Measure X) {d : ℕ} (hd : 0 < d) (E K : Set X) (hE : MeasurableSet E)
    (hEK : E ⊆ K) (hHalf : (1/2:ℝ≥0∞) ≤ μ E) {C R : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hC : C ≠ ∞) (hR : 0 < R)
    (hlocal : ∀ x ∈ E, ∀ r, 0 < r → r < R →
      μ (EMetric.ball x r) ≤ C*criticalDiameterGauge d r) :
    let b := (C*(2:ℝ≥0∞)^d)⁻¹ * (1/2:ℝ≥0∞)
    0 < b ∧ b ≤ criticalDiameterMeasure d K := by
  let T := ENNReal.ofReal criticalLogRadius
  have hT : 0 < T := ENNReal.ofReal_pos.mpr criticalLogRadius_pos
  obtain ⟨u,hu,hmin⟩ := exists_between (lt_min hR hT)
  let δ := u/2
  have hδ : 0 < δ := ENNReal.div_pos hu.ne' (by norm_num)
  have hδ₁ : δ+δ < R := by unfold δ; rw [ENNReal.add_halves]; exact hmin.trans_le (min_le_left R T)
  have hδ₂ : δ+δ < T := by unfold δ; rw [ENNReal.add_halves]; exact hmin.trans_le (min_le_right R T)
  have hd₀ : (2:ℝ≥0∞)^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdtop : (2:ℝ≥0∞)^d ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hbound := literal_critical_range_diameter_lower μ d E K hE hEK hC₀ hC hd₀ hdtop hδ hδ₁
    (criticalDiameterGauge_tendsto_zero hd)
    (fun r hr hrd => criticalDiameterGauge_doubling d hr ((add_le_add hrd hrd).trans_lt hδ₂)) hlocal
  have hm : (C*(2:ℝ≥0∞)^d) ≠ ∞ := ENNReal.mul_ne_top hC hdtop
  exact ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hm)
      (ENNReal.div_pos (by simp : (1:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ∞)).ne',
    (mul_le_mul_left' hHalf ((C*(2:ℝ≥0∞)^d)⁻¹)).trans hbound⟩

end

end CriticalRange
