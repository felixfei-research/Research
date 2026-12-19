import GranularLocalProximity
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

theorem linear_le_two_weight2 (v : Vel) : 1+‖v‖ ≤ 2*weight2 v := by
  unfold weight2
  nlinarith [sq_nonneg (‖v‖ - (1/2))]

theorem weighted_pair_integrable {f ψ : Vel → ℝ} (hf : ThirdMomentProfile f)
    (hψ : Measurable ψ) {C : ℝ} (hC : 0≤C)
    (hB : ∀ v, |ψ v| ≤ C*(1+‖v‖)) : Integrable (fun v => f v*ψ v) volume := by
  refine (hf.second.const_mul (2*C)).mono' (hf.meas.mul hψ).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  have h := (hB v).trans (mul_le_mul_of_nonneg_left (linear_le_two_weight2 v) hC)
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (f v))
  change _ ≤ (2*C)*(|f v| * weight2 v)
  nlinarith only [hh]

theorem weighted_pair_bound {f ψ : Vel → ℝ} (hf : ThirdMomentProfile f)
    (hψ : Measurable ψ) {C : ℝ} (hC : 0≤C)
    (hB : ∀ v, |ψ v| ≤ C*(1+‖v‖)) :
    |∫ v, f v*ψ v| ≤ 2*C*weightedNorm volume f := by
  refine (abs_integral_le_integral_abs).trans ?_
  unfold weightedNorm
  rw [← integral_const_mul]
  refine integral_mono ((weighted_pair_integrable hf hψ hC hB).abs)
    (hf.second.const_mul (2*C)) ?_
  intro v
  change |f v*ψ v| ≤ _ 
  rw [abs_mul]
  have h := (hB v).trans (mul_le_mul_of_nonneg_left (linear_le_two_weight2 v) hC)
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (f v))
  change _ ≤ (2*C)*(|f v| *weight2 v)
  nlinarith only [hh]

theorem entropy_density_split {g f : ℝ} (hg : 0 < g) :
    entropyDensity g f = f*Real.log (f/g)-f+g := by
  unfold entropyDensity entropyCore
  field_simp [hg.ne']

theorem relativeEntropy_eq_log_pairing {f g : Vel → ℝ} (hf : ThirdMomentProfile f)
    (hg : ThirdMomentProfile g) (hG : ∀ v,0<g v) (hm : (∫ v,f v) = ∫ v,g v)
    {C : ℝ} (hC : 0≤C) (hB : ∀ v, |testLog f g v| ≤ C*(1+‖v‖)) :
    relativeEntropy volume f g = ∫ v,f v*testLog f g v := by
  have hMeas : Measurable (testLog f g) := (hf.meas.div hg.meas).log
  have h := weighted_pair_integrable hf hMeas hC hB
  unfold relativeEntropy
  simp_rw [entropy_density_split (hG _)]
  have hplus := integral_add' (h.sub (density_integrable hf)) (density_integrable hg)
  have hsub := integral_sub' h (density_integrable hf)
  simp only [Pi.add_apply,Pi.sub_apply] at hplus hsub
  change (∫ v,f v*testLog f g v-f v+g v) = _
  rw [hplus,hsub,hm,sub_add_cancel]

theorem repaired_trial_entropy_tendsto (R : ℕ→ℝ) (hR : ∀ j,1≤R j)
    (hRt : Tendsto R atTop atTop)
    {f g ρ₀ ρ₁ η : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hη : ThirdMomentProfile η)
    (hMass : (∫ v, f v)=∫ v,g v)
    (hN : ∀ v,0≤η v) (hS : ∀ v,‖v‖<1 → η v=0)
    (hm₀ : moment 0 ρ₀=1) (hm₁ : moment 0 ρ₁=1) (hmη : moment 0 η=1)
    (hE : moment 2 ρ₀<moment 2 ρ₁) (M : ℝ)
    {c K U : ℝ} (hc : 0<c) (hK : 0≤K) (hU : 0<U)
    (hgB : ∀ v,c*Real.exp (-K*‖v‖)≤g v)
    (hfB : ∀ v,(1/2)*g v≤f v ∧ f v≤U)
    (htrial : ∀ j v, (1/2)*g v≤repairedTrial f ρ₀ ρ₁ η (R j) M v ∧
      repairedTrial f ρ₀ ρ₁ η (R j) M v≤U) :
    Tendsto (fun j => relativeEntropy volume (repairedTrial f ρ₀ ρ₁ η (R j) M) g)
      atTop (𝓝 (relativeEntropy volume f g)) := by
  let F j := repairedTrial f ρ₀ ρ₁ η (R j) M
  have hR0 j : 0<R j := zero_lt_one.trans_le (hR j)
  have hF j : ThirdMomentProfile (F j) :=
    (((hf.add (h₀.smul _)).add (h₁.smul _)).add ((hη.dilate _ (hR0 j)).smul _))
  have hDiff j : ThirdMomentProfile (F j-f) := by
    convert (hF j).add (hf.smul (-1)) using 1
    ext v
    simp [sub_eq_add_neg]
  have hg0 v : 0<g v := (show 0<c*Real.exp (-K*‖v‖) by positivity).trans_le (hgB v)
  have hf0 v : 0<f v := (mul_pos (by norm_num) (hg0 v)).trans_le (hfB v).1
  let A := |Real.log (1/2)|+|Real.log (U/c)|+K
  have hA : 0≤A := by dsimp [A]; positivity
  have hB j := log_envelope_of_exponential_tail hc hK hU hgB (htrial j)
  have hb := log_envelope_of_exponential_tail hc hK hU hgB hfB
  have hmeas j : Measurable (testLog (F j) g) := ((hF j).meas.div hg.meas).log
  have hlog v : Tendsto (fun j => testLog (F j) g v) atTop (𝓝 (testLog f g v)) :=
    (Real.continuousAt_log (div_pos (hf0 v) (hg0 v)).ne').tendsto.comp
      ((repaired_trial_pointwise R hR hRt f ρ₀ ρ₁ η hS M v).div_const _)
  have h1 : Tendsto (fun j => ∫ v, f v*testLog (F j) g v) atTop (𝓝 (∫ v,f v*testLog f g v)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun v =>
      (2*A)*(|f v| *weight2 v))
    · exact fun j => (hf.meas.mul (hmeas j)).aestronglyMeasurable
    · exact hf.second.const_mul _
    · intro j
      apply Eventually.of_forall
      intro v
      rw [Real.norm_eq_abs,abs_mul]
      have hh := mul_le_mul_of_nonneg_left ((hB j v).trans
        (mul_le_mul_of_nonneg_left (linear_le_two_weight2 v) hA)) (abs_nonneg (f v))
      nlinarith only [hh]
    · exact Eventually.of_forall fun v => (hlog v).const_mul _
  have h2 : Tendsto (fun j => ∫ v,(F j v-f v)*testLog (F j) g v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (show Tendsto (fun j => 2*A*weightedNorm volume (F j-f)) atTop (𝓝 0) by
        simpa using (repaired_trial_L2 R hR hRt hf h₀ h₁ hη hN M).const_mul (2*A))
    rw [Real.norm_eq_abs]
    exact weighted_pair_bound (hDiff j) (hmeas j) hA (hB j)
  have row (j) : relativeEntropy volume (F j) g =
      (∫ v,(F j v-f v)*testLog (F j) g v)+(∫ v,f v*testLog (F j) g v) := by
    have hfMass : (∫ v,F j v)=∫ v,g v := by
      rw [←moment_zero, (repairedTrial_moments hf h₀ h₁ hη hm₀ hm₁ hmη hE (R j) M (hR0 j)).1,
        moment_zero,hMass]
    rw [relativeEntropy_eq_log_pairing (hF j) hg hg0 hfMass hA (hB j)]
    have h := integral_add' (weighted_pair_integrable (hDiff j) (hmeas j) hA (hB j))
      (weighted_pair_integrable hf (hmeas j) hA (hB j))
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [← h]
    congr 1
    funext v
    ring
  have hb₀ := relativeEntropy_eq_log_pairing hf hg hg0 hMass hA hb
  rw [hb₀]
  simpa [F,row] using h2.add h1

end GranularLocal
