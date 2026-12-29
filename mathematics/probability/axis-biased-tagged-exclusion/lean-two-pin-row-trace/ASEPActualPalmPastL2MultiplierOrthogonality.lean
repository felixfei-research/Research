import ASEPActualPalmMarkedMixedRawEndpointEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmIntegrablePastMultiplierZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:Ω→ℝ) (hf:@StronglyMeasurable Ω ℝ _ m₀ f) (hfg:Integrable (fun a=>f a*g a) μ):
    (∫a,f a*g a ∂μ)=0:=by
  letI:MeasurableSpace Ω:=m₀
  let F:=fun (n:ℕ) a=>max (-(n:ℝ)) (min (n:ℝ) (f a))
  have hF:∀n,StronglyMeasurable (F n):=fun n=>((measurable_const.max (measurable_const.min hf.measurable))).stronglyMeasurable
  have hB:∀n a,|F n a|≤(n:ℝ):=by
    intro n a
    unfold F
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (min_le_left _ _)⟩
  have hB':∀n a,|F n a|≤|f a|:=by
    intro n a
    unfold F
    apply abs_le.mpr
    constructor
    · exact (le_min ((neg_nonpos.mpr (abs_nonneg (f a))).trans (Nat.cast_nonneg n)) (neg_abs_le (f a))).trans (le_max_right _ _)
    · exact max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))
  have H:∀n:ℕ,(∫a,F n a*g a ∂μ)=0:=fun n=>actualPalmBoundedPastMultiplierZero hm μ g hg h0 (F n) (hF n) n (Nat.cast_nonneg _) (Eventually.of_forall (hB n))
  have Hlim:Tendsto (fun n:ℕ=>∫a,F n a*g a ∂μ) atTop (𝓝 (∫a,f a*g a ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun a=>‖f a*g a‖)
    · intro n
      exact ((hF n).mono hm).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · exact hfg.norm
    · intro n
      apply Eventually.of_forall
      intro a
      rw [norm_mul,norm_mul,Real.norm_eq_abs (F n a),Real.norm_eq_abs (f a)]
      exact mul_le_mul_of_nonneg_right (hB' n a) (norm_nonneg _)
    · apply Eventually.of_forall
      intro a
      have he:∀ᶠn:ℕ in atTop,F n a=f a:=by
        have h:=((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (|f a|))
        filter_upwards [h] with n hn
        unfold F
        rw [min_eq_right ((le_abs_self _).trans hn),max_eq_right (by linarith [neg_abs_le (f a)])]
      exact tendsto_const_nhds.congr' (he.mono fun n hn=>by change f a*g a=F n a*g a;rw [hn])
  simp_rw [H] at Hlim
  exact tendsto_nhds_unique Hlim tendsto_const_nhds

#print axioms actualPalmIntegrablePastMultiplierZero
end
end ASEPTwoPin
