import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
namespace AnnularDominance

theorem eventual_factor {K V C p : ℝ} (hV : 0 < V) (hC : 0 ≤ C)
    (hp : 2 < p ∨ (p = 2 ∧ K < V)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
      c * e ^ (-2 : ℝ) ≤ -K * e ^ (-2 : ℝ) + V * e ^ (-p) - C := by
  have hinv : Tendsto (fun e : ℝ => e⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
  have hsq : Tendsto (fun e : ℝ => (e⁻¹) ^ (2:ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2)).comp hinv
  rcases hp with hp | ⟨rfl,hVK⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    have hpow : Tendsto (fun e : ℝ => (e⁻¹) ^ (p-2)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hp)).comp hinv
    filter_upwards [hpos, (tendsto_atTop.1 hsq) 1,
      (tendsto_atTop.1 hpow) ((K+C+1)/V)] with e he hs hv
    have hlin := (div_le_iff₀ hV).mp hv
    have ha : 0 ≤ (e⁻¹) ^ (2:ℝ) := Real.rpow_nonneg (by positivity) _
    have hm := mul_le_mul_of_nonneg_right hlin ha
    have hc := mul_le_mul_of_nonneg_left hs hC
    simp only [Real.inv_rpow he.le, ← Real.rpow_neg he.le] at hm hc
    have hmul : e ^ (-(p-2)) * e ^ (-2:ℝ) = e ^ (-p) := by
      rw [← Real.rpow_add he, show -(p-2) + (-2) = -p by ring]
    calc
      _ ≤ (K+C+1)*e^(-2:ℝ) - K*e^(-2:ℝ)-C := by nlinarith
      _ ≤ _ := by
        calc
          _ ≤ (e ^ (-(p-2))*V*e^(-2:ℝ)) - K*e^(-2:ℝ)-C := by linarith
          _ = _ := by rw [mul_comm _ V, mul_assoc, hmul]; ring
  · refine ⟨(V-K)/2, by linarith, ?_⟩
    filter_upwards [hpos, (tendsto_atTop.1 hsq) (C/((V-K)/2))] with e he hs
    have h := (div_le_iff₀ (by linarith : 0 < (V-K)/2)).mp hs
    simp only [Real.inv_rpow he.le, ← Real.rpow_neg he.le] at h
    nlinarith

theorem endpoint_diverges {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (d : ℝ) :
    Tendsto (fun e : ℝ => e^d * Real.exp (c*t/(3*e^2))) (𝓝[>] 0) atTop := by
  have hs : Tendsto (fun e : ℝ => (e⁻¹) ^ (2:ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2)).comp tendsto_inv_nhdsGT_zero
  refine ((tendsto_exp_mul_div_rpow_atTop (d/2) (c*t/3) (by positivity)).comp hs).congr' ?_
  filter_upwards [show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin] with e he
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity : 0 ≤ e⁻¹), show (2:ℝ)*(d/2)=d by ring,
    Real.inv_rpow he.le d, div_inv_eq_mul, mul_comm,
    Real.rpow_two, inv_pow]
  congr 2
  ring

end AnnularDominance
#print axioms AnnularDominance.eventual_factor
#print axioms AnnularDominance.endpoint_diverges
