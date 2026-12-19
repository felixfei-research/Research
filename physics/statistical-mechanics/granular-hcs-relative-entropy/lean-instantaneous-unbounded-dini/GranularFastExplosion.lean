import GranularFastConvergence
import GranularDrift
open Set Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem fast_cooling_diverges {e : ℝ} (he : 0<e) (he1 : e<1)
    {f g ρ₀ ρ₁ η : Vel → ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g)
    (h₀ : ThirdMomentProfile ρ₀) (h₁ : ThirdMomentProfile ρ₁) (hη : ThirdMomentProfile η)
    (hg0 : ∀ v,0≤g v) (hη0 : ∀v,0≤η v)
    (hgM : (∫ v,g v)=1) (hηM : 0<thirdMom η)
    (hpos : ∀ᶠ j in atTop, ∀ v, (1/2)*g v+fastMass j*dilate (fastR j) η v≤fastTrial f ρ₀ ρ₁ η j v) :
    Tendsto (fun j=>cooling e (fastTrial f ρ₀ ρ₁ η j)) atTop atTop := by
  let F j := fastTrial f ρ₀ ρ₁ η j
  let S j := dilate (fastR j) η
  let c := collisionConstant e/3
  have hc : 0<c := by
    unfold c collisionConstant
    have hx : 0 < 1-e^2 := by nlinarith [mul_pos (sub_pos.mpr he1) (show 0<1+e by linarith)]
    positivity
  have hlim : Tendsto (fun j=>cubicPair (S j) g/(fastR j)^3) atTop (𝓝 (thirdMom η)) := by
    simpa only [S,thirdMom,hgM,mul_one] using
      cross_normalized_dominated fastR one_le_fastR fastR_tendsto η g hη.meas hg.meas hη.third hg.third
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [hpos,hlim.eventually_const_lt (show thirdMom η/2<thirdMom η by linarith),
    fastN_tendsto.eventually_gt_atTop (M/(c*(thirdMom η)/4))] with j hj htail hn
  have hSD : ThirdMomentProfile (S j) := hη.dilate _ (fastR_pos j)
  have hFD : ThirdMomentProfile (F j) := fast_trial_profile hf h₀ h₁ hη j
  have hS0 v : 0≤S j v := by
    unfold S dilate
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (fastR_pos j).le _)) (hη0 _)
  have hF₁ v : fastMass j*S j v≤F j v := (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hg0 v))).trans (hj v)
  have hF₂ v : (1/2)*g v≤F j v := (le_add_of_nonneg_right (mul_nonneg (fastMass_pos j).le (hS0 v))).trans (hj v)
  have hp : cubicPair ((fastMass j) • S j) ((1/2:ℝ) • g)≤cubicPair (F j) (F j) := by
    unfold cubicPair
    apply integral_mono
      (cubic_pair_integrable (hSD.smul _).meas (hg.smul _).meas (hSD.smul _).third (hg.smul _).third)
      (cubic_pair_integrable hFD.meas hFD.meas hFD.third hFD.third)
    intro z
    change (fastMass j * S j z.1)*((1/2)*g z.2)*‖z.1-z.2‖^3 ≤
      F j z.1*F j z.2*‖z.1-z.2‖^3
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hF₁ z.1) (hF₂ z.2) (mul_nonneg (by norm_num) (hg0 _))
        ((mul_nonneg (fastMass_pos j).le (hS0 z.1)).trans (hF₁ z.1))) (by positivity)
  rw [cubicPair_smul_left,cubicPair_smul_right] at hp
  have hjp : 0<(fastR j)^3 := pow_pos (fastR_pos j) _
  have htail' := (lt_div_iff₀ hjp).mp htail
  have hm := mul_le_mul_of_nonneg_left htail'.le (show 0≤fastMass j/2 from div_nonneg (fastMass_pos j).le (by norm_num))
  have k : (fastMass j/2)*((thirdMom η/2)*(fastR j)^3)=fastN j*thirdMom η/4 := by
    calc
      _ = (fastMass j*(fastR j)^3)*thirdMom η/4 := by ring
      _ = _ := by rw [fastMass_cubic]
  rw [k] at hm
  have hQ : fastN j*thirdMom η/4≤cubicPair (F j) (F j) := by linarith only [hm,hp]
  have hA := mul_le_mul_of_nonneg_left hQ hc.le
  have hposC : 0<c*thirdMom η/4 := by positivity
  have hN := (div_lt_iff₀ hposC).mp hn
  change M≤c*cubicPair (F j) (F j)
  nlinarith only [hA,hN]

theorem fast_drift_limit (f g ρ₀ ρ₁ η B : Vel→ℝ) {C : ℝ}
    (hbase : Integrable (fun v => (f v-g v)*B v) volume)
    (h0 : Integrable (fun v => ρ₀ v*B v) volume)
    (h1 : Integrable (fun v => ρ₁ v*B v) volume)
    (hShell : ∀ j, Integrable (fun v => dilate (fastR j) η v*B v) volume)
    (hTail : ∀ j, |∫ v, dilate (fastR j) η v*B v|≤C*(1+fastR j)) :
    Tendsto (fun j => driftFunctional (fastTrial f ρ₀ ρ₁ η j) g B)
      atTop (𝓝 (driftFunctional f g B)) := by
  let a₀ j := γ₀ ρ₀ ρ₁ η (fastR j) (fastN j)
  let a₁ j := γ₁ ρ₀ ρ₁ η (fastR j) (fastN j)
  obtain ⟨ha₀,ha₁⟩ := fast_coefficients_vanish ρ₀ ρ₁ η
  have heq j : driftFunctional (fastTrial f ρ₀ ρ₁ η j) g B =
      driftFunctional f g B + a₀ j*(∫ v,ρ₀ v*B v) + a₁ j*(∫ v,ρ₁ v*B v) +
        fastMass j*(∫ v, dilate (fastR j) η v*B v) := by
    unfold driftFunctional
    have hh : (fun v => (fastTrial f ρ₀ ρ₁ η j v-g v)*B v) =
      fun v => (f v-g v)*B v + a₀ j*(ρ₀ v*B v) + a₁ j*(ρ₁ v*B v) +
      fastMass j*(dilate (fastR j) η v*B v) := by
      rw [fast_trial_decompose]
      funext v
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hh]
    change (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))+
      (fun v => a₁ j*(ρ₁ v*B v))) v + fastMass j*(dilate (fastR j) η v*B v)) = _
    rw [integral_add ((hbase.add (h0.const_mul (a₀ j))).add (h1.const_mul (a₁ j))) ((hShell j).const_mul (fastMass j))]
    rw [show (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))+
      (fun v => a₁ j*(ρ₁ v*B v))) v) = _ from integral_add (hbase.add (h0.const_mul (a₀ j))) (h1.const_mul (a₁ j))]
    rw [show (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))) v) = _ from integral_add hbase (h0.const_mul (a₀ j))]
    simp only [integral_const_mul]
  have ht : Tendsto (fun j => fastMass j*(∫ v, dilate (fastR j) η v*B v)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    apply squeeze_zero (g:=fun j => C*(fastMass j+((fastN j)⁻¹)^3))
    · intro j; positivity
    · intro j
      rw [abs_mul,abs_of_pos (fastMass_pos j)]
      have hw : fastMass j*fastR j=((fastN j)⁻¹)^3 := by
        unfold fastR fastMass
        field_simp [(fastN_pos j).ne']
      exact (mul_le_mul_of_nonneg_left (hTail j) (fastMass_pos j).le).trans_eq
        (by linear_combination C*hw)
    · have hi := tendsto_inv_atTop_zero.comp fastN_tendsto
      simpa [Function.comp_def] using (fastMass_tendsto.add (hi.pow 3)).const_mul C
  have hh := ((((tendsto_const_nhds : Tendsto (fun _ : ℕ => driftFunctional f g B) atTop (𝓝 (driftFunctional f g B))).add (ha₀.mul_const (∫ v, ρ₀ v*B v))).add
    (ha₁.mul_const (∫ v, ρ₁ v*B v))).add ht)
  simpa only [heq,zero_mul,add_zero,a₀,a₁] using hh

end GranularLocal
