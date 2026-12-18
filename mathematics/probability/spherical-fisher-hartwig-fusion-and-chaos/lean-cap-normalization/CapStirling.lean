import CapRatio
import Mathlib.Analysis.SpecialFunctions.Stirling
open Set Filter
open scoped Topology
noncomputable section
namespace SphericalCap

def smallFactor (n i : ℕ) : ℝ := 1-(i:ℝ)/n

theorem smallFactor_power (i : ℕ) :
    Tendsto (fun n : ℕ => smallFactor n i ^ (n-i)) atTop (𝓝 (Real.exp (-(i:ℝ)))) := by
  have h := Real.tendsto_one_add_div_pow_exp (-(i:ℝ))
  have h1 : Tendsto (fun n : ℕ => smallFactor n i) atTop (𝓝 1) := by
    simpa [smallFactor] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
       Tendsto (fun n : ℕ => (i:ℝ)/n) atTop (𝓝 0))
  have h2 := h.div (h1.pow i) (by simp : (1:ℝ)^i ≠ 0)
  rw [one_pow, div_one] at h2
  apply h2.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi : (i:ℝ) < n := by exact_mod_cast hn
  have hb : smallFactor n i ≠ 0 := (sub_pos.mpr ((div_lt_one hn0).2 hi)).ne'
  change (1 + -(i:ℝ)/(n:ℝ))^n / smallFactor n i ^ i = _
  have he : (1 + -(i:ℝ)/(n:ℝ)) = smallFactor n i := by simp [smallFactor, neg_div, sub_eq_add_neg]
  have hm : smallFactor n i ^ n = smallFactor n i ^ (n-i) * smallFactor n i ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hn.le]
  rw [he, hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]

theorem scaled_falling_power (m : ℕ) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.range m, smallFactor n i ^ (n-m)) atTop
      (𝓝 (Real.exp (-∑ i ∈ Finset.range m, (i:ℝ)))) := by
  classical
  have h (i : ℕ) (hi : i ∈ Finset.range m) :
      Tendsto (fun n : ℕ => smallFactor n i ^ (n-m)) atTop (𝓝 (Real.exp (-(i:ℝ)))) := by
    have h1 : Tendsto (fun n : ℕ => smallFactor n i) atTop (𝓝 1) := by
      simpa [smallFactor] using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (i:ℝ)/n) atTop (𝓝 0))
    have h2 := (smallFactor_power i).div (h1.pow (m-i)) (by simp : (1:ℝ)^(m-i) ≠ 0)
    rw [one_pow, div_one] at h2
    apply h2.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    have him : i < m := Finset.mem_range.mp hi
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hi' : (i:ℝ) < n := by exact_mod_cast (show i < n by omega)
    have hb : smallFactor n i ≠ 0 := (sub_pos.mpr ((div_lt_one hn0).2 hi')).ne'
    change smallFactor n i ^ (n-i) / smallFactor n i ^ (m-i) = _
    have hm : smallFactor n i ^ (n-i) = smallFactor n i ^ (n-m) * smallFactor n i ^ (m-i) := by
      rw [← pow_add, show n-m+(m-i)=n-i by omega]
    rw [hm, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
  simpa only [← Real.exp_sum, Finset.sum_neg_distrib] using tendsto_finset_prod (Finset.range m) h

#print axioms scaled_falling_power

theorem smallFactor_tendsto (i : ℕ) :
    Tendsto (fun n : ℕ => smallFactor n i) atTop (𝓝 1) := by
  simpa [smallFactor] using tendsto_const_nhds.sub
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (i:ℝ)/n) atTop (𝓝 0))

def normalizedStirlingBlock (m : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β*m) * (Real.sqrt 2 * Stirling.stirlingSeq n)⁻¹ ^ m *
    (∏ i ∈ Finset.range m, smallFactor n i ^ (n-m)) *
    (∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (k+1), smallFactor n i)

theorem normalizedStirlingBlock_limit (m : ℕ) (β : ℝ) :
    Tendsto (normalizedStirlingBlock m β) atTop
      (𝓝 (Real.exp (-β*m) * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ ^ m *
        Real.exp (-∑ i ∈ Finset.range m, (i:ℝ)))) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (Real.sqrt 2)
  have hp := (hst.inv₀ (by positivity : Real.sqrt 2 * Real.sqrt Real.pi ≠ 0)).pow m
  have he := scaled_falling_power m
  have hf (k : ℕ) : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (k+1), smallFactor n i)
      atTop (𝓝 1) := by
    simpa using tendsto_finset_prod (Finset.range (k+1)) (fun i _ => smallFactor_tendsto i)
  have hff : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range m,
      ∏ i ∈ Finset.range (k+1), smallFactor n i) atTop (𝓝 1) := by
    simpa using tendsto_finset_prod (Finset.range m) (fun k _ => hf k)
  change Tendsto (fun n => Real.exp (-β*m) * (Real.sqrt 2 * Stirling.stirlingSeq n)⁻¹ ^ m *
    (∏ i ∈ Finset.range m, smallFactor n i ^ (n-m)) *
    (∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (k+1), smallFactor n i)) atTop _
  simpa using ((hp.const_mul (Real.exp (-β*m))).mul he).mul hff

#print axioms normalizedStirlingBlock_limit
end SphericalCap
