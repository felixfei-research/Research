import WassersteinHermiteCurlVariationDraft
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem dir_integral_by_parts_C1 (a χ : E → ℝ)
    (ha : ContDiff ℝ 1 a) (hχ : SmoothTest χ) (v : E) :
    (∫ x, a x*dir χ v x ∂ν) = -∫ x, dir a v x*χ x ∂ν := by
  have ha' : Continuous (dir a v) :=
    (ha.contDiff_fderiv_apply (m:=0) (by norm_num)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hχ' := smooth_direction χ hχ v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ha'.mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left)
    ((ha.continuous.mul hχ'.1.continuous).integrable_of_hasCompactSupport hχ'.2.mul_left)
    ((ha.continuous.mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left)
    (ha.differentiable (by norm_num)) (hχ.1.differentiable (by simp))

theorem dir_continuous_of_C1 {a : E → ℝ} (ha : ContDiff ℝ 1 a) (v : E) :
    Continuous (dir a v) :=
  (ha.contDiff_fderiv_apply (m:=0) (by norm_num)).continuous.comp
    (continuous_id.prodMk continuous_const)

theorem continuous_eq_zero_of_all_tests (f : E → ℝ) (hf : Continuous f)
    (ht : ∀ χ, SmoothTest χ → (∫ x, f x*χ x ∂ν)=0) : ∀ x, f x=0 := by
  have hpos (g : E → ℝ) (hg : Continuous g)
      (htg : ∀ χ, SmoothTest χ → (∫ x, g x*χ x ∂ν)=0) (x : E) : ¬ 0<g x := by
    intro h
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (Ioi_mem_nhds h))
    let χ : ContDiffBump x := ⟨ε/2,ε,by positivity,by linarith⟩
    have hprod : Continuous (fun y=>g y*χ y) := hg.mul (χ.contDiff (n:=1)).continuous
    have hnonneg : 0≤fun y=>g y*χ y := by
      intro y
      by_cases hy : y∈ball x ε
      · exact mul_nonneg (show 0≤g y from (hsub hy).le) χ.nonneg
      · have hz : χ y=0 := χ.zero_of_le_dist (by
          simpa only [mem_ball,not_lt] using hy)
        simp [hz]
    have hnz : g x*χ x≠0 := mul_ne_zero h.ne'
      (by rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]; norm_num)
    have hlt := integral_pos_of_integrable_nonneg_nonzero (μ:=ν) hprod
      (hprod.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left) hnonneg hnz
    exact hlt.ne' (htg χ ⟨χ.contDiff,χ.hasCompactSupport⟩)
  intro x
  apply le_antisymm (le_of_not_gt (hpos f hf ht x))
  have negpos : ¬ 0< -(f x) := hpos (-f) hf.neg (fun χ hχ => by
    simpa only [Pi.neg_apply,neg_mul,integral_neg,ht χ hχ,neg_zero]) x
  linarith

set_option maxHeartbeats 1200000 in
theorem curl_zero_of_rotated_tests (a b : E → ℝ) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (u v : E)
    (ht : ∀ χ, SmoothTest χ → (∫ x, a x*dir χ v x-b x*dir χ u x ∂ν)=0) :
    ∀ x, dir a v x=dir b u x := by
  have ht' (χ : E → ℝ) (hχ : SmoothTest χ) :
      (∫ x, (dir a v x-dir b u x)*χ x ∂ν)=0 := by
    have ia : Integrable (fun x=>dir a v x*χ x) ν :=
      ((dir_continuous_of_C1 ha v).mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left
    have ib : Integrable (fun x=>dir b u x*χ x) ν :=
      ((dir_continuous_of_C1 hb u).mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left
    simp_rw [sub_mul]
    rw [integral_sub ia ib]
    have hh := ht χ hχ
    rw [integral_sub, dir_integral_by_parts_C1 ν a χ ha hχ v,
      dir_integral_by_parts_C1 ν b χ hb hχ u] at hh
    · linarith
    · exact (ha.continuous.mul (smooth_direction χ hχ v).1.continuous).integrable_of_hasCompactSupport
        (smooth_direction χ hχ v).2.mul_left
    · exact (hb.continuous.mul (smooth_direction χ hχ u).1.continuous).integrable_of_hasCompactSupport
        (smooth_direction χ hχ u).2.mul_left
  intro x
  have e := continuous_eq_zero_of_all_tests ν
    (fun x=>dir a v x-dir b u x)
    ((dir_continuous_of_C1 ha v).sub (dir_continuous_of_C1 hb u)) ht' x
  exact sub_eq_zero.mp e
#print axioms curl_zero_of_rotated_tests
end WassersteinHermite
