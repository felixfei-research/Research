import GranularObstruction
open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

theorem entropy_quadratic_pointwise {x : ℝ} (h : 0 < x) :
    0 ≤ entropyCore x ∧ entropyCore x ≤ (x-1)^2 := by
  have hs := entropy_core_support h.le (y := 1) zero_lt_one
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
  unfold entropyCore at *
  norm_num at hs
  exact ⟨hs,by nlinarith only [ht]⟩

theorem seed_entropy_small {g χ : Vel→ℝ} (hg : ThirdMomentProfile g)
    (hχ : ThirdMomentProfile χ) (hG : ∀ v,0<g v)
    {Q ε : ℝ} (hQ : 0≤Q) (hε : 0≤ε)
    (hc : ∀ v, |χ v|≤Q*g v) (hsm : ε*Q < 1) :
    relativeEntropy volume (g+ε•χ) g ≤ ε^2*Q*(∫ v, |χ v|) := by
  let f := g+ε•χ
  have hf : ThirdMomentProfile f := hg.add (hχ.smul ε)
  have hF v : 0<f v := by
    have hlow : -ε*(Q*g v)≤ε*χ v := by
      have ha := (neg_abs_le (χ v)).trans' (neg_le_neg (hc v))
      simpa [mul_neg] using mul_le_mul_of_nonneg_left ha hε
    have hpos := mul_lt_mul_of_pos_right hsm (hG v)
    change 0<g v+ε*χ v
    nlinarith only [hpos,hlow]
  have hpt v : 0≤entropyDensity (g v) (f v) ∧
      entropyDensity (g v) (f v) ≤ ε^2*Q*|χ v| := by
    have h := entropy_quadratic_pointwise (div_pos (hF v) (hG v))
    have hs := mul_le_mul_of_nonneg_left h.2 (hG v).le
    have hsq : g v*(f v/g v-1)^2 = ε^2*(χ v)^2/g v := by
      change g v*((g v+ε*χ v)/g v-1)^2 = _
      field_simp [(hG v).ne']
      ring
    rw [hsq] at hs
    have he : (χ v)^2/g v≤Q*|χ v| := by
      apply (div_le_iff₀ (hG v)).2
      have hr := mul_le_mul_of_nonneg_right (hc v) (abs_nonneg (χ v))
      rw [← pow_two,sq_abs] at hr
      nlinarith only [hr]
    refine ⟨mul_nonneg (hG v).le h.1,hs.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left he (sq_nonneg ε)
    simpa only [← mul_div_assoc,← mul_assoc] using hh
  have hDom := (density_integrable hχ).abs.const_mul (ε^2*Q)
  have hMeas : Measurable (fun v => entropyDensity (g v) (f v)) := by
    unfold entropyDensity entropyCore
    have := hf.meas
    have := hg.meas
    fun_prop
  have hI : Integrable (fun v => entropyDensity (g v) (f v)) volume :=
    hDom.mono' hMeas.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hpt v).1]
      exact (hpt v).2)
  unfold relativeEntropy
  rw [← integral_const_mul]
  exact integral_mono hI hDom (fun v => (hpt v).2)

def RadialOnVelocity (f : Vel→ℝ) : Prop := ∀ v w, ‖v‖=‖w‖ → f v=f w

theorem smooth_repaired_radial {g χ ρ₀ ρ₁ η : Vel→ℝ}
    (hg : ContDiff ℝ ⊤ g) (hχ : ContDiff ℝ ⊤ χ)
    (h₀ : ContDiff ℝ ⊤ ρ₀) (h₁ : ContDiff ℝ ⊤ ρ₁) (hη : ContDiff ℝ ⊤ η)
    (rg : RadialOnVelocity g) (rχ : RadialOnVelocity χ)
    (r₀ : RadialOnVelocity ρ₀) (r₁ : RadialOnVelocity ρ₁) (rη : RadialOnVelocity η)
    (R M ε : ℝ) (hR : 0<R) {K B : ℝ}
    (hχc : ∀ v, K≤‖v‖ → χ v=0)
    (h₀c : ∀ v, K≤‖v‖ → ρ₀ v=0) (h₁c : ∀ v, K≤‖v‖ → ρ₁ v=0)
    (hηc : ∀ v, B≤‖v‖ → η v=0) :
    let F := repairedTrial (g+ε•χ) ρ₀ ρ₁ η R (M*ε)
    ContDiff ℝ ⊤ F ∧ RadialOnVelocity F ∧
      ∀ v, max K (R*B) ≤ ‖v‖ → F v=g v := by
  dsimp only
  constructor
  · unfold repairedTrial trial core dilate
    have hD : ContDiff ℝ ⊤ (fun v : Vel => η (R⁻¹ • v)) :=
      hη.comp (contDiff_id.const_smul (R⁻¹))
    have hD' := hD.const_smul ((R^3)⁻¹ : ℝ)
    apply ContDiff.add
    · exact ((hg.add (hχ.const_smul ε)).add (h₀.const_smul (γ₀ ρ₀ ρ₁ η R (M*ε)))).add (h₁.const_smul (γ₁ ρ₀ ρ₁ η R (M*ε)))
    · convert hD'.const_smul ((M*ε)/R^3) using 1
  constructor
  · intro v w h
    have h' : ‖(R⁻¹:ℝ) • v‖=‖(R⁻¹:ℝ) • w‖ := by simp [norm_smul,h]
    simp [repairedTrial,trial,core,dilate,rg _ _ h,rχ _ _ h,r₀ _ _ h,r₁ _ _ h,rη _ _ h']
  · intro v hv
    have hhK := (le_max_left K (R*B)).trans hv
    have hvB : B ≤ ‖(R⁻¹:ℝ) • v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      exact (le_inv_mul_iff₀ hR).2 (by simpa [mul_comm] using (le_max_right K (R*B)).trans hv)
    simp [repairedTrial,trial,core,dilate,hχc v hhK,h₀c v hhK,h₁c v hhK,hηc _ hvB]

theorem radial_zero_momentum {f : Vel→ℝ} (h : RadialOnVelocity f) :
    (∫ v : Vel, f v • v) = 0 := by
  have hmp := Measure.integral_comp_smul (volume : Measure Vel) (fun v : Vel => f v • v) (-1:ℝ)
  have hmp' : (∫ v : Vel, f (-v) • (-v)) = ∫ v : Vel,f v • v := by
    simpa [abs_inv,abs_pow] using hmp
  have hneg (v : Vel) : f (-v) • (-v) = -(f v • v) := by
    rw [h _ _ (norm_neg v),smul_neg]
  simp_rw [hneg,integral_neg] at hmp'
  have hh := congrArg (fun y : Vel => y+(∫ v : Vel, f v • v)) hmp'
  have h2 : (2:ℝ) • (∫ v : Vel,f v • v) = 0 := by
    rw [two_smul]
    simpa using hh.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
end GranularLocal
