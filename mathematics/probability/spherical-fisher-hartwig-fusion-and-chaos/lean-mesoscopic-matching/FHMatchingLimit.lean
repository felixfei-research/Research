import FHCappedProfile

open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace FHActual
noncomputable section

def matchingConstant {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (C₁ : Fin n→ℝ) :=
  (∏ i,C₁ i)*(∏ ij∈pairSet n, (Real.exp (-(1/2:ℝ))/‖ξ ij.1-ξ ij.2‖)^pairPower γ ij)

lemma matching_coefficient_exp {n : ℕ} (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (C₁ : Fin n→ℝ)
    (hξ : Function.Injective ξ) (hOne : ∀ i,0<C₁ i) :
    Real.exp (matchingLogCoefficient γ ξ C₁)=matchingConstant γ ξ C₁ := by
  unfold matchingLogCoefficient matchingConstant pairLogConst
  rw [Real.exp_add,Real.exp_sum,Real.exp_sum]
  congr 1
  · exact Finset.prod_congr rfl (fun i _=>Real.exp_log (hOne i))
  · apply Finset.prod_congr rfl
    intro ij hij
    have hd : 0<‖ξ ij.1-ξ ij.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he=>((Finset.mem_filter.mp hij).2.ne) (hξ he)))
    have he : 0<Real.exp (-(1/2:ℝ))/‖ξ ij.1-ξ ij.2‖ := div_pos (Real.exp_pos _) hd
    rw [Real.rpow_def_of_pos he,Real.log_div (Real.exp_ne_zero _) hd.ne',Real.log_exp]
    unfold siteLogConst
    rw [mul_comm]

lemma actual_matching_log_difference_small {n : ℕ} (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ)
    (Cα : ℝ) (h : MicroscopicComparison σ Cα γ ξ) :
    Tendsto (fun b=>profileLogDifference σ Cα γ ξ (sample b) b) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hn := sample_atTop (h.comparison (ε/2) (by positivity))
  filter_upwards [hn,eventually_ge_atTop (1:ℝ)] with b hb h1
  rw [Real.dist_eq,sub_zero]
  exact (hb b h1 (sample_in_matching_window h1)).trans_lt (by linarith)

theorem actual_profile_matching_limit {n : ℕ}
    (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    (prior : SeparatedSpherePrior σ γ ξ) {c : ℝ} (hc : 0<c)
    (hMargin : ∀ ij∈pairSet n, c<2*‖ξ ij.1-ξ ij.2‖)
    (Cα : ℝ) (h : MicroscopicComparison σ Cα γ ξ) :
    Tendsto (fun b=>actualProfile Cα γ ξ b*b^(pairTotal γ)) atTop
      (𝓝 (matchingConstant γ ξ prior.C₁)) := by
  have hp := physical_separated_log_limit σ γ ξ hξ prior hc hMargin atTop sample id
    sample_atTop (eventually_gt_atTop _) sample_scaled_small sample_separated_error
  have hd := actual_matching_log_difference_small σ γ ξ Cα h
  have hlog : Tendsto (fun b=>Real.log (actualProfile Cα γ ξ b)+pairTotal γ*Real.log b) atTop
      (𝓝 (matchingLogCoefficient γ ξ prior.C₁)) := by
    have he := hp.sub hd
    simp only [sub_zero] at he
    refine he.congr (fun b=> ?_)
    unfold physicalLogScaled profileLogDifference
    simp only [id_eq]
    ring
  have hc' := Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos] at hc'
  refine hc'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  change Real.exp (Real.log (actualProfile Cα γ ξ b)+pairTotal γ*Real.log b)= _
  rw [Real.exp_add,Real.exp_log (profile_positive h hb),Real.rpow_def_of_pos hb,mul_comm (pairTotal γ)]

theorem actual_profile_eq3_ratio {n : ℕ}
    (σ : Measure Point) (γ : Fin n→ℝ) (ξ : Fin n→ℂ) (hξ : Function.Injective ξ)
    (prior : SeparatedSpherePrior σ γ ξ) {c : ℝ} (hc : 0<c)
    (hMargin : ∀ ij∈pairSet n, c<2*‖ξ ij.1-ξ ij.2‖)
    (Cα : ℝ) (h : MicroscopicComparison σ Cα γ ξ) :
    Tendsto (fun b=>actualProfile Cα γ ξ b /
        (b^(-pairTotal γ)*matchingConstant γ ξ prior.C₁)) atTop (𝓝 1) := by
  let m := matchingConstant γ ξ prior.C₁
  have hm : m≠0 := ne_of_gt (by unfold m; rw [←matching_coefficient_exp γ ξ prior.C₁ hξ prior.onePos]; positivity)
  have hh := (actual_profile_matching_limit σ γ ξ hξ prior hc hMargin Cα h).div_const m
  rw [div_self hm] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  change actualProfile Cα γ ξ b*b^(pairTotal γ)/m = actualProfile Cα γ ξ b/(b^(-pairTotal γ)*m)
  rw [Real.rpow_neg hb.le]
  have hB : b^(pairTotal γ)≠0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp [hB,hm]
end
end FHActual
