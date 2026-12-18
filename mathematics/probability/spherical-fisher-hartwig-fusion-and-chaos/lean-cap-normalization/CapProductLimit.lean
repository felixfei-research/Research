import CapProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
open Set Filter
open scoped Topology
noncomputable section
namespace SphericalCap
open Finset

lemma nested_prod_sub_le (r : ℕ → ℝ) (h0 : ∀ j, 0 ≤ r j) (h1 : ∀ j, r j ≤ 1)
    (k l : ℕ) (hkl : k ≤ l) :
    |(∏ j ∈ range l, r j)-(∏ j ∈ range k, r j)| ≤
      ∑ j ∈ Ico k l, (1-r j) := by
  have hdis : Disjoint (range k) (Ico k l) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have := (Finset.mem_Ico.mp hi2).1
    have := Finset.mem_range.mp hi1
    omega
  have hu : range k ∪ Ico k l = range l := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [← hu, prod_union hdis]
  have hp0 : 0 ≤ ∏ j ∈ range k, r j := prod_nonneg fun j _ => h0 j
  have hp1 : ∏ j ∈ range k, r j ≤ 1 := prod_le_one (fun j _ => h0 j) (fun j _ => h1 j)
  have hq1 : ∏ j ∈ Ico k l, r j ≤ 1 := prod_le_one (fun j _ => h0 j) (fun j _ => h1 j)
  have he : ((∏ j ∈ range k, r j)*(∏ j ∈ Ico k l, r j) - ∏ j ∈ range k, r j) =
    -(∏ j ∈ range k, r j)*(1-∏ j ∈ Ico k l, r j) := by ring
  rw [he, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hq1))]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hq1) hp1).trans
    (product_deficit_le_sum _ _ (fun j _ => h0 j) (fun j _ => h1 j))

theorem triangular_product_limit (r : ℕ → ℕ → ℝ) (R : ℕ → ℝ)
    (h0 : ∀ n j, 0 ≤ r n j) (h1 : ∀ n j, r n j ≤ 1)
    (hc : ∀ j, Tendsto (fun n => r n j) atTop (𝓝 (R j)))
    (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j) (hB : Summable B)
    (hb : ∀ n j, 1-r n j ≤ B j)
    {L : ℝ} (hL : Tendsto (fun k => ∏ j ∈ range k, R j) atTop (𝓝 L)) :
    Tendsto (fun n => ∏ j ∈ range n, r n j) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := hB.hasSum.tendsto_sum_nat
  obtain ⟨K₁,hK₁⟩ := (Metric.tendsto_atTop.mp hsum) (ε/3) (by positivity)
  obtain ⟨K₂,hK₂⟩ := (Metric.tendsto_atTop.mp hL) (ε/3) (by positivity)
  let k := max K₁ K₂
  have hsmall : (∑' j, B j) - ∑ j ∈ range k, B j < ε/3 := by
    have hh := hK₁ k (le_max_left _ _)
    rw [Real.dist_eq] at hh
    linarith [neg_le_abs (∑ j ∈ range k, B j - ∑' j, B j)]
  have hp := tendsto_finset_prod (range k) (fun j _ => hc j)
  obtain ⟨K₃,hK₃⟩ := (Metric.tendsto_atTop.mp hp) (ε/3) (by positivity)
  refine ⟨max k K₃, fun n hn => ?_⟩
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hbnd := nested_prod_sub_le (r n) (h0 n) (h1 n) k n hkn
  have hlim : (∑ j ∈ Ico k n, (1-r n j)) ≤ (∑' j, B j) - ∑ j ∈ range k, B j := by
    refine (Finset.sum_le_sum fun i _ => hb n i).trans ?_
    rw [sum_Ico_eq_sub _ hkn]
    exact sub_le_sub_right (hB.sum_le_tsum (range n) (fun j _ => hB0 j)) _
  rw [← Real.dist_eq] at hbnd
  calc
    dist _ _ ≤ dist (∏ j ∈ range n, r n j) (∏ j ∈ range k, r n j) +
      dist (∏ j ∈ range k, r n j) L := dist_triangle _ _ _
    _ ≤ dist (∏ j ∈ range n, r n j) (∏ j ∈ range k, r n j) +
      (dist (∏ j ∈ range k, r n j) (∏ j ∈ range k, R j) +
      dist (∏ j ∈ range k, R j) L) := add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by
      have hh := hK₃ n ((le_max_right _ _).trans hn)
      have hh' := hK₂ k (le_max_right _ _)
      linarith [hbnd.trans hlim]

#print axioms triangular_product_limit

theorem actual_positive_tprod_limit (r : ℕ → ℕ → ℝ) (R B : ℕ → ℝ)
    (h0 : ∀ n j, 0 ≤ r n j) (h1 : ∀ n j, r n j ≤ 1)
    (hR0 : ∀ j, 0 < R j) (hR1 : ∀ j, R j ≤ 1)
    (hc : ∀ j, Tendsto (fun n => r n j) atTop (𝓝 (R j)))
    (hB0 : ∀ j, 0 ≤ B j) (hB : Summable B)
    (hb : ∀ n j, 1-r n j ≤ B j) (hbR : ∀ j, 1-R j ≤ B j) :
    0 < (∏' j, R j) ∧
      Tendsto (fun n => ∏ j ∈ range n, r n j) atTop (𝓝 (∏' j, R j)) := by
  have hs : Summable (fun j => ‖R j-1‖) := by
    apply hB.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hR1 j))]
    linarith [hbR j]
  have hsum := multipliable_one_add_of_summable hs
  have he (j : ℕ) : 1+(R j-1) = R j := by ring
  simp_rw [he] at hsum
  have hn := tprod_one_add_ne_zero_of_summable (f := fun j => R j-1)
    (fun j => by rw [he]; exact (hR0 j).ne') hs
  simp_rw [he] at hn
  refine ⟨lt_of_le_of_ne ?_ (Ne.symm hn), ?_⟩
  · have hlim : Tendsto (fun n : ℕ => ∏ j ∈ range n, R j) atTop (𝓝 (∏' j, R j)) := hsum.hasProd.tendsto_prod_nat
    exact ge_of_tendsto (x := (atTop : Filter ℕ)) hlim (Eventually.of_forall fun n => Finset.prod_nonneg fun j _ => (hR0 j).le)
  · exact triangular_product_limit r R h0 h1 hc B hB0 hB hb hsum.hasProd.tendsto_prod_nat

#print axioms actual_positive_tprod_limit
end SphericalCap
