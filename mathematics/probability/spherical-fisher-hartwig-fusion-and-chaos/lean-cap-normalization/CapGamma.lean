import SphericalCap
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace SphericalCap

def scaledBeta (c n : ℕ) (x : ℝ) : ℝ :=
  (Ioc 0 (n:ℝ)).indicator (fun x => (1-x/n)^(n-c)) x

theorem scaledBeta_tendsto (c : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => scaledBeta c n x) atTop (𝓝 (Real.exp (-x))) := by
  have hn : Tendsto (fun n : ℕ => 1-x/(n:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => x/(n:ℝ)) atTop (𝓝 0))
  have hp := (Real.tendsto_one_add_div_pow_exp (-x)).div (hn.pow c)
    (by simp : (1:ℝ)^c ≠ 0)
  rw [one_pow, div_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (⌈x⌉₊+1)] with n hc hxn
  have hlt : x < (n:ℝ) := by
    have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil _
    exact hle.trans_lt (by exact_mod_cast (show ⌈x⌉₊ < n by omega))
  have hb : 0 < 1-x/(n:ℝ) := sub_pos.mpr ((div_lt_one (hx.trans hlt)).2 hlt)
  change (1 + -x / (n:ℝ)) ^ n / (1-x/(n:ℝ))^c = scaledBeta c n x
  have hm : x ∈ Ioc 0 (n:ℝ) := ⟨hx,hlt.le⟩
  rw [scaledBeta, indicator_of_mem hm, neg_div, ← sub_eq_add_neg]
  have he : (1-x/(n:ℝ))^n = (1-x/(n:ℝ))^(n-c) * (1-x/(n:ℝ))^c := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  rw [he, mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')]

theorem scaledBeta_bound (c n : ℕ) (hn : 2*c ≤ n) {x : ℝ} (hx : 0 < x) :
    0 ≤ scaledBeta c n x ∧ scaledBeta c n x ≤ Real.exp (-x/2) := by
  by_cases hm : x ∈ Ioc 0 (n:ℝ)
  · have hnpos : 0 < (n:ℝ) := hx.trans_le hm.2
    have hb : 0 ≤ 1-x/(n:ℝ) := sub_nonneg.mpr ((div_le_one hnpos).2 hm.2)
    rw [scaledBeta, indicator_of_mem hm]
    refine ⟨pow_nonneg hb _, ?_⟩
    calc
      _ ≤ (Real.exp (-x/(n:ℝ)))^(n-c) :=
        pow_le_pow_left₀ hb (by simpa only [neg_div, sub_eq_neg_add] using Real.add_one_le_exp (-x/(n:ℝ))) _
      _ = Real.exp ((-x/(n:ℝ)) * ((n-c:ℕ):ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hh : (n:ℝ) / 2 ≤ ((n-c:ℕ):ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hh : (2*(c:ℝ)) ≤ (n:ℝ) := by exact_mod_cast hn
          linarith
        have hi := mul_le_mul_of_nonpos_left hh (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) hnpos.le)
        convert hi using 1
        field_simp
  · rw [scaledBeta, indicator_of_notMem hm]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

#print axioms scaledBeta_tendsto
#print axioms scaledBeta_bound

theorem scaledBeta_weighted_integral (c : ℕ) (w : ℝ → ℝ)
    (hw : Measurable w) (hi : IntegrableOn (fun x => Real.exp (-x/2) * |w x|) (Ioi 0)) :
    Tendsto (fun n => ∫ x in Ioi 0, scaledBeta c n x * w x) atTop
      (𝓝 (∫ x in Ioi 0, Real.exp (-x) * w x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => Real.exp (-x/2) * |w x|)
    (Eventually.of_forall fun n => ?_) ?_ hi ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.mul _ hw
    exact (((measurable_const.sub (measurable_id.div_const (n:ℝ))).pow_const
      (n-c)).indicator measurableSet_Ioc)
  · filter_upwards [eventually_ge_atTop (2*c)] with n hn
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hb := scaledBeta_bound c n hn hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => (scaledBeta_tendsto c hx).mul_const (w x)

#print axioms scaledBeta_weighted_integral
end SphericalCap
