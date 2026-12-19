import GranularFastConvergence
import GranularDrift

open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem fast_entropy_limit {f g ρ₀ ρ₁ η : Vel → ℝ}
    (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hη : ThirdMomentProfile η)
    (hMass : (∫ v, f v)=∫ v,g v)
    (hN : ∀ v,0≤η v) (hS : ∀ v,‖v‖<1 → η v=0)
    (hm₀ : moment 0 ρ₀=1) (hm₁ : moment 0 ρ₁=1) (hmη : moment 0 η=1)
    (hE : moment 2 ρ₀<moment 2 ρ₁)
    {c K U : ℝ} (hc : 0<c) (hK : 0≤K) (hU : 0<U)
    (hgB : ∀ v,c*Real.exp (-K*‖v‖)≤g v)
    (hfB : ∀ v,(1/2)*g v≤f v ∧ f v≤U)
    (htrial : ∀ᶠ j in atTop, ∀ v, (1/2)*g v≤fastTrial f ρ₀ ρ₁ η j v ∧ fastTrial f ρ₀ ρ₁ η j v≤U) :
    Tendsto (fun j => relativeEntropy volume (fastTrial f ρ₀ ρ₁ η j) g)
      atTop (𝓝 (relativeEntropy volume f g)) := by
  let F j := fastTrial f ρ₀ ρ₁ η j
  have hF j : ThirdMomentProfile (F j) := fast_trial_profile hf h₀ h₁ hη j
  have hDiff j : ThirdMomentProfile (F j-f) := by
    convert (hF j).add (hf.smul (-1)) using 1
    ext v
    simp [sub_eq_add_neg]
  have hg0 v : 0<g v := (show 0<c*Real.exp (-K*‖v‖) by positivity).trans_le (hgB v)
  have hf0 v : 0<f v := (mul_pos (by norm_num) (hg0 v)).trans_le (hfB v).1
  let A := |Real.log (1/2)|+|Real.log (U/c)|+K
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : ∀ᶠ j in atTop, ∀ v, |testLog (F j) g v|≤A*(1+‖v‖) :=
    htrial.mono fun _ h => log_envelope_of_exponential_tail hc hK hU hgB h
  have hb := log_envelope_of_exponential_tail hc hK hU hgB hfB
  have hmeas j : Measurable (testLog (F j) g) := ((hF j).meas.div hg.meas).log
  have hlog v : Tendsto (fun j => testLog (F j) g v) atTop (𝓝 (testLog f g v)) :=
    (Real.continuousAt_log (div_pos (hf0 v) (hg0 v)).ne').tendsto.comp
      ((fast_trial_pointwise f ρ₀ ρ₁ η hS v).div_const _)
  have h1 : Tendsto (fun j => ∫ v, f v*testLog (F j) g v) atTop (𝓝 (∫ v,f v*testLog f g v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun v =>
      (2*A)*(|f v| *weight2 v))
    · exact Eventually.of_forall (fun j => (hf.meas.mul (hmeas j)).aestronglyMeasurable)
    · filter_upwards [hB] with j hBj
      apply ae_of_all
      intro v
      rw [Real.norm_eq_abs,abs_mul]
      have hh := mul_le_mul_of_nonneg_left ((hBj v).trans
        (mul_le_mul_of_nonneg_left (linear_le_two_weight2 v) hA)) (abs_nonneg (f v))
      nlinarith only [hh]
    · exact hf.second.const_mul _
    · exact ae_of_all _ (fun v => (hlog v).const_mul _)
  have h2 : Tendsto (fun j => ∫ v,(F j v-f v)*testLog (F j) g v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
      (show Tendsto (fun j => 2*A*weightedNorm volume (F j-f)) atTop (𝓝 0) by
        simpa using (fast_trial_weighted_L2 (f:=f) h₀ h₁ hη hN).const_mul (2*A))
    filter_upwards [hB] with j hBj
    rw [Real.norm_eq_abs]
    exact weighted_pair_bound (hDiff j) (hmeas j) hA hBj
  have row : ∀ᶠ j in atTop, relativeEntropy volume (F j) g =
      (∫ v,(F j v-f v)*testLog (F j) g v)+(∫ v,f v*testLog (F j) g v) := by
    filter_upwards [hB] with j hBj
    have hfMass : (∫ v,F j v)=∫ v,g v := by
      rw [←moment_zero]
      change moment 0 (repairedTrial f ρ₀ ρ₁ η (fastR j) (fastN j)) = _
      rw [(repairedTrial_moments hf h₀ h₁ hη hm₀ hm₁ hmη hE _ _ (fastR_pos j)).1,moment_zero,hMass]
    rw [relativeEntropy_eq_log_pairing (hF j) hg hg0 hfMass hA hBj]
    have h := integral_add' (weighted_pair_integrable (hDiff j) (hmeas j) hA hBj)
      (weighted_pair_integrable hf (hmeas j) hA hBj)
    simp only [Pi.add_apply,Pi.sub_apply] at h
    rw [← h]
    congr 1
    funext v
    ring
  rw [relativeEntropy_eq_log_pairing hf hg hg0 hMass hA hb]
  have ht := h2.add h1
  rw [zero_add] at ht
  exact ht.congr' (row.mono fun _ h=>h.symm)

theorem physical_direct_term_bound {σ : Measure Impact} [IsFiniteMeasure σ]
    {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    {F φ : Vel→ℝ} (hF : ThirdMomentProfile F) (hφ : Measurable φ)
    (hB : ∀ v, |φ v|≤C*(1+‖v‖)) :
    |collisionWeak σ volume e F φ|≤16*C*σ.real univ*(weightedNorm volume F)^2 := by
  have heq : collisionWeak σ volume e F φ = (1/2)*fullPairing σ volume e F F φ := by
    rw [collisionWeak, fullPairing,integral_prod _
      (fullPairing_integrable he he1 hC hF.meas hF.meas hφ hF.second hF.second hB)]
  rw [heq,abs_mul,abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
  have h := mul_le_mul_of_nonneg_left (fullPairing_bound (σ:=σ) he he1 hC hF.meas hF.meas hφ hF.second hF.second hB)
    (by norm_num : (0:ℝ)≤1/2)
  nlinarith only [h]

theorem weightedNorm_actual_mass_energy {F : Vel→ℝ} (hF : ThirdMomentProfile F)
    (h0 : ∀ v,0≤F v) :
    weightedNorm volume F=moment 0 F+moment 2 F := by
  unfold weightedNorm weight2
  simp_rw [abs_of_nonneg (h0 _),mul_add,mul_one]
  rw [integral_add (density_integrable hF) (moment_integrable hF (by decide))]
  rw [moment_zero]
  rfl

end GranularLocal
