import CaflischPalm
import Mathlib.MeasureTheory.Function.L2Space
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
namespace CaflischStokes
variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem real_L2_inner_of_functions (μ : Measure Ω) (V W : Ω → ℝ)
    (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) :
    ⟪hV.toLp V,hW.toLp W⟫_ℝ = ∫ x,V x*W x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV.coeFn_toLp,hW.coeFn_toLp] with x hx hy
  simp [hx,hy,mul_comm]

theorem centered_bernoulli_row_projection (μ : Measure Ω) (Y : Ω → ℝ)
    (hy : MemLp Y 2 μ) (B : ι → Ω → ℝ) (hb : ∀ j, MemLp (B j) 2 μ) (d : ι → ℝ)
    {p : ℝ} (hp : 0 < p*(1-p))
    (hGram : ∀ i j, (∫ x,B i x * B j x ∂μ) = if i=j then 1 else 0)
    (hFirst : ∀ j, (∫ x,B j x*Y x ∂μ) = Real.sqrt (p*(1-p))*d j) :
    (p*(1-p))*(∑ j,(d j)^2) ≤ ∫ x,(Y x)^2 ∂μ := by
  classical
  let v (j) := (hb j).toLp (B j)
  have hov : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [show ⟪v i,v j⟫_ℝ=(∫ x,B i x*B j x ∂μ) from
      real_L2_inner_of_functions μ _ _ (hb i) (hb j)]
    exact hGram i j
  have hbs := hov.sum_inner_products_le (s := univ) (hy.toLp Y)
  have hv (j : ι) : ⟪v j,hy.toLp Y⟫_ℝ = Real.sqrt (p*(1-p))*d j :=
    (real_L2_inner_of_functions μ _ _ (hb j) hy).trans (hFirst j)
  simp_rw [hv,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hp.le,← mul_sum] at hbs
  rw [← real_inner_self_eq_norm_sq, real_L2_inner_of_functions μ Y Y hy hy] at hbs
  simpa only [pow_two] using hbs

theorem palm_bit_influence_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (palm : Measure Ξ) [IsProbabilityMeasure palm] (W : Ξ→ℝ) (hW : MemLp W 2 palm)
    (p κ vol : ℝ) (hp : 0 < p) (hpp : p < 1)
    (conditional : Ω → ι → Measure Ξ)
    (Y : Ω → ι → Ξ → ℝ) (coin : Ω → ι → ι → Ξ → ℝ) (d : Ω → ι → ι → ℝ)
    (D : ι → ι → ℝ)
    (hrow : ∀ x i, MemLp (Y x i) 2 (conditional x i))
    (hcoin : ∀ x i j, MemLp (coin x i j) 2 (conditional x i))
    (hGram : ∀ x i j k, (∫ u,coin x i j u*coin x i k u ∂conditional x i) =
        if j=k then 1 else 0)
    (hFirst : ∀ x i j, (∫ u,coin x i j u*Y x i u ∂conditional x i) =
        Real.sqrt (p*(1-p))*d x i j)
    (hd : ∀ i j, MemLp (fun x => d x i j) 2 μ)
    (hY : ∀ i, Integrable (fun x => ∫ u,(Y x i u)^2 ∂conditional x i) μ)
    (hD : ∀ i j, D i j = ∫ x,d x i j ∂μ)
    (hpalm : p*(∑ i, ∫ x, ∫ u,(Y x i u)^2 ∂conditional x i ∂μ) ≤
      κ*vol*variance W palm) :
    p^2*(1-p)*(∑ i,∑ j,(D i j)^2) ≤ κ*vol*variance W palm := by
  have hCoeff : 0 ≤ p*(1-p) := mul_nonneg hp.le (sub_nonneg.mpr hpp.le)
  have hDsq (i j : ι) : (D i j)^2 ≤ ∫ x,(d x i j)^2 ∂μ := by
    rw [hD]
    exact square_of_mean_bound μ _ ((hd i j).integrable (by norm_num)) (hd i j).integrable_sq
  have hRow : ∀ i, (p*(1-p))*(∑ j, (D i j)^2) ≤ ∫ x, ∫ u,(Y x i u)^2 ∂conditional x i ∂μ := by
    intro i
    have hcost := (integrable_finset_sum (univ : Finset ι) (fun j _ =>
      (hd i j).integrable_sq)).const_mul (p*(1-p))
    have h := integral_mono hcost (hY i) (fun x =>
      centered_bernoulli_row_projection (conditional x i) _ (hrow x i) _ (hcoin x i)
        _ (mul_pos hp (sub_pos.mpr hpp)) (hGram x i) (hFirst x i))
    rw [integral_const_mul,integral_finset_sum _ (fun j _ => (hd i j).integrable_sq)] at h
    exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hDsq i j)) hCoeff).trans h
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hRow i)
  rw [← mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  exact (show p^2*(1-p)*(∑ i,∑ j,(D i j)^2) ≤ _ by simpa [pow_two,mul_assoc] using h').trans hpalm
end CaflischStokes
