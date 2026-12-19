import NonMongeRate
import NonMongeSymmetry

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace NonMongeCoulomb

variable {S : Type*} [MeasurableSpace S]
variable {Spin : Type*} [Fintype Spin]

def physicalEnergy (ψ : Spin→Config→ℂ) (Dψ : Spin→Cartesian→Config→ℂ) (h : ℝ) :=
  (cost (waveLaw ψ)).toReal + h^4/2*(∫ q, gradientDensity Dψ q)

theorem actual_nonmonge_lower_for_wave
    (C : Charts S) (μ : Measure S) (D : ContactData C μ)
    (f : X→ℝ) (hm : Measurable f) (hi : Integrable f (target C μ))
    (g₁ g₂ : S→ℝ)
    (h0 : ∀ x, f (C.site 0 x)=0) (h1 : ∀ x, f (C.site 1 x)=g₁ x)
    (h2 : ∀ x, f (C.site 2 x)=0) (h3 : ∀ x, f (C.site 3 x)=g₂ x)
    (h4 : ∀ x, f (C.site 4 x)=0)
    (T : NormalTubeData D.u f (inside C))
    (ψ : Spin→Config→ℂ) (Dψ : Spin→Cartesian→Config→ℂ)
    [IsProbabilityMeasure (waveLaw ψ)]
    (hF : feasible (target C μ) (waveLaw ψ))
    (hCost : cost (waveLaw ψ) ≠ ⊤)
    (hmψ : Measurable (amplitudeDensity ψ))
    (hGrad : Integrable (gradientDensity Dψ) volume)
    (hCross : Integrable (fieldCross ψ Dψ T.field) volume)
    (hField : Integrable (fun q => fieldNormSq T.field q*amplitudeDensity ψ q) volume)
    (hDiv : Integrable T.divW (waveLaw ψ))
    (hIBP : ∫ q, fieldCross ψ Dψ T.field q = -(∫ q, T.divW q ∂waveLaw ψ)/2)
    (h : ℝ) (hp : 0<h) (hs : h≤1) :
    (cost (optimalPlan C μ)).toReal+h^2*branchZ μ g₁ g₂-
      (T.D+T.P*|branchZ μ g₁ g₂|)*h^3 ≤ physicalEnergy ψ Dψ h := by
  have hInside := feasible_ae_inside C μ (waveLaw ψ) hF
  have hFin := (ae_lt_top measurable_coulomb hCost).mono (fun _ hq => hq.ne)
  have hPos : ∀ᵐ q ∂waveLaw ψ, 0≤slack D.u q := by
    filter_upwards [hInside,hFin] with q hq hQ
    exact sub_nonneg.mpr (D.below q hq hQ)
  have hWeight : Measurable (fun q => ENNReal.ofReal (amplitudeDensity ψ q)) := hmψ.ennreal_ofReal
  have hN : ∀ᵐ q ∂waveLaw ψ, fieldNormSq T.field q ≤ 2*slack D.u q := by
    filter_upwards [hInside,hFin,hPos] with q hQ hf hv
    exact actual_tubular_vector_floor T q hQ hv hf
  have hVol : ∀ᵐ q ∂volume, fieldNormSq T.field q*amplitudeDensity ψ q ≤
      2*slack D.u q*amplitudeDensity ψ q := by
    have hb := (ae_withDensity_iff hWeight).1 hN
    filter_upwards [hb] with q hq
    have nn : 0≤amplitudeDensity ψ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : amplitudeDensity ψ q=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (hq (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact lt_of_le_of_ne nn (Ne.symm hz))) nn
  obtain ⟨hiu,heu⟩ := dual_integral (target C μ) (waveLaw ψ) hF D.measurable_u D.integrable_u
  obtain ⟨hif,hef⟩ := exact_branch_observable C μ (waveLaw ψ) hF f hm hi g₁ g₂ h0 h1 h2 h3 h4
  have hci := integrable_toReal_of_lintegral_ne_top measurable_coulomb.aemeasurable hCost
  have hsl : Integrable (slack D.u) (waveLaw ψ) := hci.sub hiu
  have hslVol : Integrable (fun q => slack D.u q * amplitudeDensity ψ q) volume := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hWeight.aemeasurable
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).1 hsl
    convert h using 1
    funext q
    have nn : 0≤amplitudeDensity ψ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp [ENNReal.toReal_ofReal nn,smul_eq_mul,mul_comm]
  have hSquare := slack_energy_square ψ Dψ T.field (slack D.u) T.divW h hmψ hGrad hCross hField hslVol hVol hIBP
  have he : (∫ q, slack D.u q ∂waveLaw ψ) =
      (cost (waveLaw ψ)).toReal-(cost (optimalPlan C μ)).toReal := by
    unfold slack
    rw [integral_sub hci hiu,heu, (plan_value C μ D).2,
      integral_toReal measurable_coulomb.aemeasurable (hFin.mono fun _ hz => lt_top_iff_ne_top.mpr hz)]
    rfl
  have hDef : ∀ᵐ q ∂waveLaw ψ, dual f q ≤ T.divW q/2+T.D*h+(T.P/h)*slack D.u q := by
    filter_upwards [hInside,hFin,hPos] with q hQ hf hv
    exact tubular_observable_error T q hQ hf hv h hp hs
  have hint : Integrable (fun q => T.divW q/2+T.D*h+(T.P/h)*slack D.u q) (waveLaw ψ) :=
    (((hDiv.div_const _).add (integrable_const _)).add (hsl.const_mul _))
  have hIntegral := integral_mono_ae hif hint hDef
  have hCalc : branchZ μ g₁ g₂ ≤
      (∫ q, T.divW q ∂waveLaw ψ)/2+T.D*h+(T.P/h)*(∫ q, slack D.u q ∂waveLaw ψ) := by
    rw [hef] at hIntegral
    rw [integral_add (f:=fun q => T.divW q/2+T.D*h) (g:=fun q => (T.P/h)*slack D.u q)
      ((hDiv.div_const _).add (integrable_const _)) (hsl.const_mul _),
      integral_add (f:=fun q=>T.divW q/2) (g:=fun _=>T.D*h) (hDiv.div_const _) (integrable_const _),
      integral_div,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at hIntegral
    simpa only [integral_const_mul] using hIntegral
  let E := (∫ q, slack D.u q ∂waveLaw ψ) + h^4/2*(∫ q, gradientDensity Dψ q)
  have hkin : 0≤∫ q, gradientDensity Dψ q := integral_nonneg
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hve : (∫ q, slack D.u q ∂waveLaw ψ) ≤ E := by
    dsimp [E]
    linarith [mul_nonneg (show 0≤h^4/2 by positivity) hkin]
  have hpD : 0≤T.D := mul_nonneg (by linarith [T.Apos]) T.Bpos
  have hpP : 0≤T.P := add_nonneg (div_nonneg hpD (div_pos T.cpos (by norm_num)).le) (div_nonneg T.Epos T.vpos.le)
  have hScaled : h^2*branchZ μ g₁ g₂ ≤ E+T.D*h^3+(T.P*h)*(∫ q, slack D.u q ∂waveLaw ψ) := by
    calc
      _≤h^2*((∫ q, T.divW q ∂waveLaw ψ)/2+T.D*h+(T.P/h)*(∫ q, slack D.u q ∂waveLaw ψ)) :=
        mul_le_mul_of_nonneg_left hCalc (sq_nonneg _)
      _ = h^2/2*(∫ q, T.divW q ∂waveLaw ψ)+T.D*h^3+(T.P*h)*(∫ q, slack D.u q ∂waveLaw ψ) := by
        field_simp
      _≤_ := add_le_add_right (add_le_add_right hSquare _) _
  have hL := universal_lower_rearrange hp hpD hpP hve hScaled
  dsimp [E] at hL
  rw [he] at hL
  unfold physicalEnergy
  linarith only [hL]

end NonMongeCoulomb
