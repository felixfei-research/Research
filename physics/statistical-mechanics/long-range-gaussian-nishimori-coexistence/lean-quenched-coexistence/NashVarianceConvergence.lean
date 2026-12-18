import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
variable {Ω : Type*} [MeasurableSpace Ω]

def variancePartial (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range (n+1), X j

lemma variancePartial_succ (X : ℕ → Ω → ℝ) (n : ℕ) :
    variancePartial X (n+1) = variancePartial X n + X (n+1) := Finset.sum_range_succ ..

lemma independent_partial_variance {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ→Ω→ℝ}
    (hi : iIndepFun X μ) (hm : ∀ n,MemLp (X n) 2 μ)
    (hz : ∀ n,∫ ω,X n ω ∂μ=0) (s : Finset ℕ) :
    (∫ ω,((∑ n ∈ s,X n) ω)^2 ∂μ) = ∑ n ∈ s,variance (X n) μ := by
  have hpair : Set.Pairwise (↑s : Set ℕ) fun i j=>IndepFun (X i) (X j) μ :=
    fun i _ j _ hn=>hi.indepFun hn
  have H := IndepFun.variance_sum (fun i _=>hm i) hpair
  have hZ : (∫ ω,(∑ n ∈ s,X n) ω ∂μ)=0 := by
    simp_rw [Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _=>(hm i).integrable (by norm_num))]
    simp [hz]
  rw [variance_eq_sub (memLp_finset_sum' s (fun i _=>hm i)),hZ,zero_pow (by norm_num),sub_zero] at H
  exact H

/-- Independent, centered increments with summable variance have almost surely convergent
partial sums, in the original ordering. No absolute-moment summability is assumed. -/
theorem independent_summable_variance_ae {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ→Ω→ℝ}
    (hi : iIndepFun X μ) (hm : ∀ n,MemLp (X n) 2 μ) (hM : ∀ n,StronglyMeasurable (X n))
    (hz : ∀ n,∫ ω,X n ω ∂μ=0) (hs : Summable fun n=>variance (X n) μ) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n=>variancePartial X n ω) atTop (𝓝 c) := by
  let L := Filtration.natural X hM
  let S := variancePartial X
  have W (n : ℕ) : MemLp (S n) 2 μ := memLp_finset_sum' _ (fun i _=>hm i)
  have II (n : ℕ) : Integrable (S n) μ := (W n).integrable (by norm_num)
  have ha : Adapted L S := by
    intro n
    unfold S variancePartial
    apply Finset.stronglyMeasurable_sum
    intro j hj
    apply Measurable.stronglyMeasurable
    have hj' : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hL : MeasurableSpace.comap (X j) inferInstance ≤ L n := by
      change _ ≤ ⨆ i ≤ n, MeasurableSpace.comap (X i) inferInstance
      exact le_iSup_of_le j (le_iSup_of_le hj' le_rfl)
    exact Measurable.of_comap_le hL
  have hmart : Martingale S L μ := by
    apply martingale_nat ha II
    intro n
    change S n =ᵐ[μ] μ[variancePartial X (n+1)|L n]
    rw [variancePartial_succ]
    have A := condExp_add (II n) ((hm (n+1)).integrable (by norm_num)) (L n)
    have B := hi.condExp_natural_ae_eq_of_lt hM (Nat.lt_succ_self n)
    rw [hz] at B
    have C := condExp_of_stronglyMeasurable (L.le n) (ha n) (II n)
    filter_upwards [A,B] with x hx hx'
    change S n x = _
    rw [hx]
    change S n x = μ[S n|L n] x + μ[X (n+1)|L n] x
    rw [C,hx',add_zero]
  let tot : ℝ := ∑' n,variance (X n) μ
  have ht : ∀ n, (∫ ω,(S n ω)^2 ∂μ)≤tot := by
    intro n
    change (∫ ω,((∑ j ∈ Finset.range (n+1),X j) ω)^2 ∂μ) ≤ _
    rw [independent_partial_variance hi hm hz]
    exact hs.sum_le_tsum _ (fun j _=>variance_nonneg _ _)
  have hN (n : ℕ) : eLpNorm (S n) 1 μ ≤ (ENNReal.ofReal tot)^(1/2:ℝ) := by
    apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2) (W n).aestronglyMeasurable).trans
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)]
    norm_num only [ENNReal.toReal_ofNat]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    have HH : (fun x=>‖S n x‖ₑ^(2:ℝ)) = fun x=>ENNReal.ofReal ((S n x)^2) := by
      funext x
      rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [Real.rpow_two,sq_abs]
    rw [HH,← ofReal_integral_eq_lintegral_ofReal (W n).integrable_sq
      (Eventually.of_forall (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (ht n)
  let R := (ENNReal.ofReal tot)^(1/2:ℝ)
  have Rfin : R≠⊤ := by
    unfold R
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
  apply hmart.submartingale.exists_ae_tendsto_of_bdd (R:=R.toNNReal)
  intro n
  rw [ENNReal.coe_toNNReal Rfin]
  exact hN n

#print axioms independent_summable_variance_ae
end NishimoriCoexistence
