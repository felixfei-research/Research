import ZwartTailWeights
import ZwartLocalTail
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Set Finset MeasureTheory Filter
open scoped BigOperators ENNReal
namespace ZwartStationary

theorem dyadic_mean_budget (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable id ν)
    {r : ℝ} (hr : 0 ≤ r) (J : ℕ) :
    ∑ j ∈ Finset.range J, ZwartDyadic.K r (j+1) * ν.real (Ioi (ZwartDyadic.K r (j+1))) ≤
        2 * ∫ x in Ioi (ZwartDyadic.K r J), x ∂ν := by
  classical
  let f (j : ℕ) := (Ioi (ZwartDyadic.K r (j+1))).indicator (fun _ : ℝ => ZwartDyadic.K r (j+1))
  have hf (j : ℕ) : Integrable (f j) ν := (integrable_const _).indicator measurableSet_Ioi
  have he (j : ℕ) : ∫ x, f j x ∂ν =
      ZwartDyadic.K r (j+1) * ν.real (Ioi (ZwartDyadic.K r (j+1))) := by
    rw [show f j = (Ioi (ZwartDyadic.K r (j+1))).indicator
      (fun _ : ℝ => ZwartDyadic.K r (j+1)) from rfl, integral_indicator measurableSet_Ioi]
    simp [integral_const, smul_eq_mul, mul_comm]
  simp_rw [← he]
  rw [← integral_finset_sum _ (fun j _ => hf j), ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  apply integral_mono (integrable_finset_sum _ (fun j _ => hf j))
    ((hν.const_mul 2).indicator measurableSet_Ioi)
  intro x
  have h := ZwartDyadic.tail_geometric (x := x) hr J
  simp only [ZwartDyadic.cutSum, ZwartDyadic.counted] at h
  have hx : ∑ j ∈ Finset.range J, f j x =
      ∑ j ∈ Finset.range J, if ZwartDyadic.K r (j + 1) < x then ZwartDyadic.K r (j + 1) else 0 := rfl
  change (∑ j ∈ Finset.range J, f j x) ≤ _
  rw [hx]
  simpa [Set.indicator, Set.mem_Ioi] using h

theorem exponential_dyadic_envelope {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (j : ℕ) :
    (1+C*4^j)*Real.exp (-a*(3/2)^j) ≤
      (1+C)*(24/a^4)*(64/81)^j := by
  have hpow : 0 < (3/2:ℝ)^j := by positivity
  have hfac := Real.pow_div_factorial_le_exp (x := a*(3/2)^j) (by positivity) 4
  have hexp : Real.exp (-(a*(3/2)^j)) ≤ 24/(a*(3/2)^j)^4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [show (24:ℝ)/(a*(3/2)^j)^4 =
      1 / ((a*(3/2)^j)^4/24) by field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by simpa using hfac)
  have hbase : (1:ℝ) ≤ 4^j := one_le_pow₀ (by norm_num)
  calc
    _ = (1+C*4^j)*Real.exp (-(a*(3/2)^j)) := by ring_nf
    _ ≤ (1+C*4^j)*(24/(a*(3/2)^j)^4) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ ((1+C)*4^j)*(24/(a*(3/2)^j)^4) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hbase]) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul]
      rw [show ((3/2:ℝ)^4) = 81/16 by norm_num]
      calc
        _ = ((1+C)*(24/a^4))*(4^j / (81/16)^j) := by ring
        _ = _ := by rw [← div_pow]; norm_num

end ZwartStationary

namespace ZwartStationary
open Set Finset MeasureTheory Filter
open scoped BigOperators ENNReal

theorem geometric_Ico {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (L J : ℕ) :
    ∑ j ∈ Finset.Ico L J, q^j ≤ q^L*(1-q)⁻¹ := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
  rw [← tsum_geometric_of_lt_one hq hq₁]
  exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun i _ => pow_nonneg hq i)

theorem threshold_antitone {r : ℝ} (hr : 0 ≤ r) : Antitone (ZwartDyadic.K r) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [ZwartDyadic.K_next]
  linarith [ZwartDyadic.K_nonneg hr j]

variable {I : Type*} [DecidableEq I]

theorem original_dyadic_mass_budget (X : Trace I) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : Integrable id ν) {r b t δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (M L J : ℕ)
    (hJ : ZwartDyadic.K r J ≤ b)
    (hR : ∀ i ∈ X.active t, X.residual i t ≤ r)
    (hzero : X.post (ZwartDyadic.K r L) t = ∅)
    (hlayer : ∀ j ∈ Finset.Ico L J, ((X.post (ZwartDyadic.K r (j+1)) t).card : ℝ) ≤
      2*(M:ℝ)*ν.real (Ioi (ZwartDyadic.K r (j+1))) + δ*(3/2)^j+1) :
    X.bigMass b t ≤
      8*(M:ℝ)*(∫ x in Ioi (ZwartDyadic.K r J), x ∂ν) + r*(4*δ+2*(1/2)^L) := by
  let k := ZwartDyadic.K r
  let p (j : ℕ) := ν.real (Ioi (k (j+1)))
  let v (j : ℕ) := (2*k (j+1))*((X.post (k (j+1)) t).card : ℝ)
  have hsub : Finset.Ico L J ⊆ Finset.range J := fun j hj => mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hv : ∑ j ∈ Finset.Ico L J, v j = ∑ j ∈ Finset.range J, v j := by
    refine sum_subset hsub ?_
    intro j hj hn
    have hlt : j < L := by have := mem_range.mp hj; by_contra! h; exact hn (Finset.mem_Ico.mpr ⟨h,this⟩)
    have hK : k L ≤ k (j+1) := threshold_antitone hr.le (by omega)
    have hz : X.post (k (j+1)) t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := mem_filter.mp hi
      have hn : i ∈ X.post (k L) t :=
        mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1,hK.trans_lt h.2.2.2⟩
      change i ∈ X.post (ZwartDyadic.K r L) t at hn
      simpa [hzero] using hn
    simp [v,hz]
  have hm : ∑ j ∈ Finset.Ico L J, k (j+1) * p j ≤
      2 * ∫ x in Ioi (k J), x ∂ν := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => ?_)).trans
      (dyadic_mean_budget ν hν hr.le J)
    exact mul_nonneg (ZwartDyadic.K_nonneg hr.le _) ENNReal.toReal_nonneg
  have hs : ∑ j ∈ Finset.Ico L J, (3/4:ℝ)^j ≤ 4 := by
    have h := geometric_Ico (q := 3/4) (by norm_num) (by norm_num) L J
    have ht : (3/4:ℝ)^L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have hi : ∑ j ∈ Finset.Ico L J, (1/2:ℝ)^j ≤ 2*(1/2)^L := by
    have h := geometric_Ico (q := 1/2) (by norm_num) (by norm_num) L J
    rw [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num, mul_comm] at h
    exact h
  calc
    _ ≤ ∑ j ∈ Finset.range J, v j := tail_weights X hr.le hR J hJ
    _ = ∑ j ∈ Finset.Ico L J, v j := hv.symm
    _ ≤ ∑ j ∈ Finset.Ico L J, (2*k (j+1))*(2*(M:ℝ)*p j + δ*(3/2)^j+1) := by
      exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hlayer j hj)
        (mul_nonneg (by norm_num) (ZwartDyadic.K_nonneg hr.le _)))
    _ = 4*(M:ℝ)*(∑ j ∈ Finset.Ico L J, k (j+1)*p j) +
        r*δ*(∑ j ∈ Finset.Ico L J, (3/4:ℝ)^j) + r*(∑ j ∈ Finset.Ico L J, (1/2:ℝ)^j) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hmul : (3/4:ℝ)^j = (1/2)^j*(3/2)^j := by rw [← mul_pow]; norm_num
      rw [hmul]
      simp only [k, ZwartDyadic.K, pow_succ]
      ring
    _ ≤ _ := by nlinarith only [
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*(M:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hs (mul_nonneg hr.le hδ),
      mul_le_mul_of_nonneg_left hi hr.le]
end ZwartStationary
