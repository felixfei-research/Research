import ZwartActualSSC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace ZwartStationary

theorem eligible_mark_intensity_second_moment (σ : Measure ℝ) [IsFiniteMeasure σ]
    {K r rate T L : ℝ} (hK : 0 < K) (hr : 0 < r) (hrate : 0 ≤ rate)
    (hT : 0 ≤ T) (hL : rate*T ≤ L*r^2) (hσ : Integrable (fun y : ℝ => y^2) σ) :
    stationIntensity rate T σ K ≤ (L*r^2/K^2) * ∫ x in Ioi K, x^2 ∂σ := by
  have hI : K^2 * σ.real (Ioi K) ≤ ∫ x in Ioi K, x^2 ∂σ := by
    have hi := integral_mono_ae (μ := σ.restrict (Ioi K)) (integrable_const (K^2))
      hσ.restrict (ae_restrict_mem measurableSet_Ioi |>.mono
        (fun y hy => by have hh : K < y := hy; nlinarith [sq_nonneg (y-K)]))
    simpa [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,smul_eq_mul,mul_comm]
      using hi
  have hK2 : 0 < K^2 := sq_pos_of_pos hK
  have hm := mul_le_mul_of_nonneg_right hL (show 0 ≤ σ.real (Ioi K) from ENNReal.toReal_nonneg)
  have hm' := mul_le_mul_of_nonneg_left hI (show 0 ≤ L*r^2/K^2 by
    exact div_nonneg ((mul_nonneg hrate hT).trans hL) hK2.le)
  unfold stationIntensity
  apply hm.trans
  convert hm' using 1
  field_simp

theorem fixed_threshold_intensity_goes_zero (σ : Measure ℝ) [IsFiniteMeasure σ]
    (r rate T : ℕ → ℝ) (L c : ℝ) (hc : 0 < c)
    (hσ : Integrable (fun y : ℝ => y^2) σ)
    (h : ∀ᶠ n in atTop, 0 < r n ∧ 0 ≤ rate n ∧ 0 ≤ T n ∧ rate n*T n ≤ L*(r n)^2)
    (hTail : Tendsto (fun n => ∫ x in Ioi (c*r n), x^2 ∂σ) atTop (𝓝 0)) :
    Tendsto (fun n => stationIntensity (rate n) (T n) σ (c*r n)) atTop (𝓝 0) := by
  have hq : Tendsto (fun n => (L/c^2)*(∫ x in Ioi (c*r n), x^2 ∂σ)) atTop (𝓝 0) := by
    simpa using hTail.const_mul (L/c^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
  · exact h.mono fun _ hn => mul_nonneg (mul_nonneg hn.2.1 hn.2.2.1) ENNReal.toReal_nonneg
  · filter_upwards [h] with n hn
    have hh := eligible_mark_intensity_second_moment σ (mul_pos hc hn.1) hn.1 hn.2.1 hn.2.2.1
      hn.2.2.2 hσ
    convert hh using 2
    field_simp [hn.1.ne']

end ZwartStationary

namespace ZwartStationary
open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem moment_tail_vanishes (ν : Measure ℝ) (f : ℝ → ℝ) (hf : Integrable f ν)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ x in Ioi (a n), f x ∂ν) atTop (𝓝 0) := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n => (Ioi (a n)).indicator f) (f := fun _ => (0:ℝ)) (fun x => ‖f x‖)
    (fun n => (hf.indicator measurableSet_Ioi).aestronglyMeasurable) hf.norm
    (fun n => Eventually.of_forall fun x => by by_cases hh : a n < x <;>
      simp [Set.indicator, Set.mem_Ioi, hh])
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop x |> ha.eventually] with n hn
      simp [Set.indicator, Set.mem_Ioi, not_lt.mpr hn])
  simpa using h

noncomputable def first_dyadic_below (r b : ℝ) : ℕ := by
  classical
  exact
  if h : ∃ J, ZwartDyadic.K r J ≤ b then Nat.find h else 0

theorem first_dyadic_below_spec {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b < r) :
    b/2 < ZwartDyadic.K r (first_dyadic_below r b) ∧
      ZwartDyadic.K r (first_dyadic_below r b) ≤ b := by
  classical
  have ht : Tendsto (ZwartDyadic.K r) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => r*(1/2:ℝ)^n) atTop (𝓝 0)
    simpa [ZwartDyadic.K] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul r
  obtain ⟨n,h⟩ := ((tendsto_order.1 ht).2 b hb).exists
  have hx : ∃ J, ZwartDyadic.K r J ≤ b := ⟨n,h.le⟩
  unfold first_dyadic_below
  rw [dif_pos hx]
  have hs := Nat.find_spec hx
  refine ⟨?_,hs⟩
  cases hfind : Nat.find hx with
  | zero =>
    simpa [hfind,ZwartDyadic.K] using (show b/2 < r by linarith)
  | succ J =>
    have hl : b < ZwartDyadic.K r J := by
      by_contra! hj
      have hh := Nat.find_min' hx hj
      omega
    rw [ZwartDyadic.K_next]
    linarith

end ZwartStationary

namespace ZwartStationary
open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem stationary_residual_first_moment (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable id ν) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    Tendsto (fun n => L*r n*ν.real (Ioi (c*r n))) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => c*r n) atTop atTop := Tendsto.const_mul_atTop hc hr
  have htail := moment_tail_vanishes ν id hν _ ha
  have hdom : Tendsto (fun n => (L/c)*∫ x in Ioi (c*r n), x ∂ν) atTop (𝓝 0) := by
    simpa [id] using htail.const_mul (L/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
  · exact (eventually_ge_atTop 0 |> hr.eventually).mono fun _ h =>
      mul_nonneg (mul_nonneg hL h) ENNReal.toReal_nonneg
  · apply Eventually.of_forall
    intro n
    have hI : (c*r n)*ν.real (Ioi (c*r n)) ≤ ∫ x in Ioi (c*r n), x ∂ν := by
      have hi := integral_mono_ae (μ := ν.restrict (Ioi (c*r n))) (integrable_const (c*r n))
        hν.restrict ((ae_restrict_mem measurableSet_Ioi).mono
          (fun y hy => (show c*r n < y from hy).le))
      simpa [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,smul_eq_mul,mul_comm]
        using hi
    have hmul := mul_le_mul_of_nonneg_left hI (div_nonneg hL hc.le)
    convert hmul using 1
    field_simp

theorem supplement_intensity_envelope (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : Integrable (fun y : ℝ => y^2) σ) {r rate T V : ℝ} (hr : 0 < r)
    (hR : 0 ≤ rate) (hT : 0 ≤ T) (hV : rate*T ≤ V*r^2) (j : ℕ) :
    stationIntensity rate T σ (ZwartDyadic.K r (j+1)) ≤
      (4*V*(∫ y : ℝ, y^2 ∂σ))*4^j := by
  let K := ZwartDyadic.K r (j+1)
  have hK : 0 < K := by dsimp [K,ZwartDyadic.K]; positivity
  have h := eligible_mark_intensity_second_moment σ hK hr hR hT hV hσ
  have hv : 0 ≤ V := nonneg_of_mul_nonneg_left
    ((mul_nonneg hR hT).trans hV) (sq_pos_of_pos hr)
  have hi := setIntegral_le_integral hσ (Eventually.of_forall fun y : ℝ => sq_nonneg y)
    (s := Ioi K)
  refine h.trans ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ V*r^2/K^2)).trans ?_)
  apply le_of_eq
  have hpow : (4:ℝ)^j = (2^j)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hK' : K = r/(2^(j+1)) := by simp [K,ZwartDyadic.K,div_pow,div_eq_mul_inv]
  rw [hK',hpow,pow_succ]
  field_simp [hr.ne']
  ring

end ZwartStationary
