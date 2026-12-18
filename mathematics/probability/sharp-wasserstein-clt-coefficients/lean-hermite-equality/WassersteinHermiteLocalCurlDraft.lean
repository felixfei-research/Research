import WassersteinHermiteFundamentalCurlDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem continuous_value_eq_zero_of_local_tests (f : E → ℝ) (hf : Continuous f)
    (x : E) (R : ℝ) (hR : 0<R)
    (ht : ∀ χ, SmoothTest χ → tsupport χ ⊆ ball x R → (∫ x, f x*χ x ∂ν)=0) : f x=0 := by
  have hpos (g : E → ℝ) (hg : Continuous g)
      (htg : ∀ χ, SmoothTest χ → tsupport χ ⊆ ball x R → (∫ x, g x*χ x ∂ν)=0) : ¬ 0<g x := by
    intro h
    obtain ⟨δ,hδ,hsub0⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt (Ioi_mem_nhds h))
    let ε := min δ (R/2)
    have hε : 0<ε := lt_min hδ (by linarith)
    have hsub : ball x ε ⊆ g ⁻¹' Ioi 0 := (ball_subset_ball (min_le_left _ _)).trans hsub0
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
    have hs : tsupport (χ : E → ℝ) ⊆ ball x R := by
      rw [χ.tsupport_eq]
      exact closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact hlt.ne' (htg χ ⟨χ.contDiff,χ.hasCompactSupport⟩ hs)
  apply le_antisymm (le_of_not_gt (hpos f hf ht))
  have negpos : ¬ 0< -(f x) := hpos (-f) hf.neg (fun χ hχ hs => by
    simpa only [Pi.neg_apply,neg_mul,integral_neg,ht χ hχ hs,neg_zero])
  linarith

set_option maxHeartbeats 1200000 in
theorem curl_zero_of_local_rotated_tests (a b : E → ℝ) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (u v : E)
    (x : E) (R : ℝ) (hR : 0<R)
    (ht : ∀ χ, SmoothTest χ → tsupport χ ⊆ ball x R →
      (∫ y, a y*dir χ v y-b y*dir χ u y ∂ν)=0) :
    dir a v x=dir b u x := by
  have ht' (χ : E → ℝ) (hχ : SmoothTest χ) (hs : tsupport χ ⊆ ball x R) :
      (∫ x, (dir a v x-dir b u x)*χ x ∂ν)=0 := by
    have ia : Integrable (fun x=>dir a v x*χ x) ν :=
      ((dir_continuous_of_C1 ha v).mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left
    have ib : Integrable (fun x=>dir b u x*χ x) ν :=
      ((dir_continuous_of_C1 hb u).mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left
    simp_rw [sub_mul]
    rw [integral_sub ia ib]
    have hh := ht χ hχ hs
    rw [integral_sub, dir_integral_by_parts_C1 ν a χ ha hχ v,
      dir_integral_by_parts_C1 ν b χ hb hχ u] at hh
    · linarith
    · exact (ha.continuous.mul (smooth_direction χ hχ v).1.continuous).integrable_of_hasCompactSupport
        (smooth_direction χ hχ v).2.mul_left
    · exact (hb.continuous.mul (smooth_direction χ hχ u).1.continuous).integrable_of_hasCompactSupport
        (smooth_direction χ hχ u).2.mul_left
  have e := continuous_value_eq_zero_of_local_tests ν
    (fun x=>dir a v x-dir b u x)
    ((dir_continuous_of_C1 ha v).sub (dir_continuous_of_C1 hb u)) x R hR ht'
  exact sub_eq_zero.mp e
#print axioms curl_zero_of_local_rotated_tests
end WassersteinHermite
