import LifshitzUnfolding
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

lemma log_rare_factor_bound {x : ℝ} (hx : 0≤x) (hsmall : x≤1/2) :
    |Real.log (1-x)+x|≤2*x^2 := by
  have hl := Real.abs_log_sub_add_sum_range_le (show |x|<1 by rw [abs_of_nonneg hx]; linarith) 1
  simp [abs_of_nonneg hx,add_comm x] at hl
  refine hl.trans ?_
  apply (div_le_iff₀ (by linarith)).2
  have hm := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsmall)
  nlinarith only [hm]

/-- Product of the literal Bernoulli rare-point Laplace factors. -/
theorem rare_factors_poisson {ι : Type*} (B : ℕ→Finset ι) (p : ℕ→ι→ℝ)
    (η : ℕ→ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hP : ∀ᶠ n in atTop,0≤η n ∧ ∀ i∈B n,0≤p n i ∧ p n i≤η n)
    {A : ℝ} (hS : Tendsto (fun n=>∑ i∈B n,p n i) atTop (𝓝 A)) :
    Tendsto (fun n=>∏ i∈B n,(1-p n i)) atTop (𝓝 (Real.exp (-A))) := by
  let S := fun n=>∑ i∈B n,p n i
  let L := fun n=>∑ i∈B n,Real.log (1-p n i)
  have hl : Tendsto (fun n=>|L n+S n|) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n=>2*η n*S n) atTop (𝓝 0) := by simpa using (hη.const_mul 2).mul hS
    refine squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ?_ hzero
    filter_upwards [hP,hη.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hs
    dsimp [L,S]
    rw [←Finset.sum_add_distrib]
    calc
      _ ≤ ∑ i∈B n,|Real.log (1-p n i)+p n i| := by simpa only [Real.norm_eq_abs] using norm_sum_le (B n) (fun i=>Real.log (1-p n i)+p n i)
      _ ≤ ∑ i∈B n,(2*η n)*p n i := Finset.sum_le_sum fun i hi=>by
        have h := hn.2 i hi
        exact (log_rare_factor_bound h.1 (h.2.trans hs.le)).trans
          (by nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)])
      _ = _ := by simp only [Finset.mul_sum]
  have hsum : Tendsto (fun n=>L n+S n) atTop (𝓝 0) := by
    exact (tendsto_zero_iff_norm_tendsto_zero).mpr (by simpa only [Real.norm_eq_abs] using hl)
  have hL : Tendsto L atTop (𝓝 (-A)) := by
    convert hsum.sub hS using 1
    · funext n
      change L n = L n+S n-S n
      ring
    · simp
  apply (Real.continuous_exp.continuousAt.tendsto.comp hL).congr'
  filter_upwards [hP,hη.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hs
  rw [Function.comp_apply]
  unfold L
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi=>Real.exp_log (by linarith [(hn.2 i hi).2])

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Direct multiplication of the block expectations from independence,
for arbitrary bounded nonnegative real tests on the unmodified marks. -/
theorem finite_block_laplace_product {ι : Type*}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (B : Finset ι)
    (X : ι→Ω→ℝ) (hm : ∀ i,Measurable (X i))
    (hi : iIndepFun X μ) (f : ℝ→ℝ) (hf : Measurable f) (hfn : ∀ x,0≤f x) :
    (∫ ω,Real.exp (-(∑ i∈B,f (X i ω))) ∂μ)=
      ∏ i∈B,(1-∫ ω,1-Real.exp (-f (X i ω)) ∂μ) := by
  classical
  let g := fun i : B=>fun ω=>Real.exp (-f (X i ω))
  have hg : iIndepFun g μ := (hi.precomp Subtype.val_injective).comp _
    (fun _=>Real.continuous_exp.measurable.comp hf.neg)
  have hmG : ∀ i : B,Measurable (g i) := fun i=>
    Real.continuous_exp.measurable.comp (hf.comp (hm i)).neg
  have h := hg.integral_fun_prod_eq_prod_integral (fun i=>(hmG i).aestronglyMeasurable)
  simp only [g] at h
  have heprod (ω : Ω) : (∏ i : B,Real.exp (-f (X i ω)))=∏ i∈B,Real.exp (-f (X i ω)) :=
    Finset.prod_coe_sort B (fun i=>Real.exp (-f (X i ω)))
  simp_rw [heprod,Finset.prod_coe_sort B (fun i=>∫ ω,Real.exp (-f (X i ω)) ∂μ)] at h
  calc
    _ = ∫ ω, ∏ i∈B,Real.exp (-f (X i ω)) ∂μ := by
      congr 1; funext ω
      rw [←Finset.sum_neg_distrib,Real.exp_sum]
    _ = ∏ i∈B, ∫ ω,Real.exp (-f (X i ω)) ∂μ := h
    _ = _ := Finset.prod_congr rfl fun i hi=>by
      have hin : Integrable (fun ω=>Real.exp (-f (X i ω))) μ := Integrable.of_bound
        ((Real.continuous_exp.measurable.comp (hf.comp (hm i)).neg).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω=>by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfn _)))
      rw [integral_sub (integrable_const (1:ℝ)) hin]
      simp

end LifshitzEnergy
