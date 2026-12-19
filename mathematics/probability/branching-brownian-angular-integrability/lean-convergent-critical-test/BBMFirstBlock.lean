import BBMKilledEndpoint
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace BBMConvergent
noncomputable def survivorGap (g x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (g-x)

theorem frozen_wall_first_mass {t g₀ g₁ C G : ℝ} (ht : 0<t) (hC : 0≤C)
    (hG : 0≤G) (hg : g₁-g₀≤C)
    (μ ν : Measure ℝ) (hm : μ univ≤1)
    (hg0 : ∀ᵐ x ∂μ,x≤g₀) (hg1 : g₀≤g₁)
    (hgap : ∫⁻ x,survivorGap g₀ x ∂μ≤ENNReal.ofReal G)
    (hfreeze : ν univ≤∫⁻ x,gaussianReal 0 (heatVariance t) (Icc (-(g₁-x)) (g₁-x)) ∂μ) :
    ν univ≤ENNReal.ofReal (2*(G+C)*heatCeil t) := by
  have hheat : 0≤heatCeil t := by unfold heatCeil; positivity
  have hM : Measurable (survivorGap g₀) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hi : ∫⁻ x, gaussianReal 0 (heatVariance t) (Icc (-(g₁-x)) (g₁-x)) ∂μ ≤
      ∫⁻ x,ENNReal.ofReal (2*heatCeil t)*(survivorGap g₀ x+ENNReal.ofReal C) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hg0] with x hx
    have hgx : 0≤g₁-x := by linarith
    refine (reflected_heat_survival_bound ht hgx).trans ?_
    rw [survivorGap,← ENNReal.ofReal_add (by linarith) hC,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (show g₁-x≤g₀-x+C by linarith) (show 0≤2*heatCeil t by positivity)
    nlinarith only [hh]
  refine hfreeze.trans (hi.trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,lintegral_const]
  have h1 : ENNReal.ofReal C*μ univ ≤ ENNReal.ofReal C := by
    simpa using mul_le_mul_left' hm (ENNReal.ofReal C)
  refine (mul_le_mul_left' (add_le_add hgap h1) _).trans_eq ?_
  rw [← ENNReal.ofReal_add hG hC,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem actual_killed_three_block {s g₀ g₁ C G z : ℝ} (hs : 0<s) (hC : 0≤C) (hG : 0≤G)
    (hg : g₁-g₀≤C) (μ ν : Measure ℝ) (hm : μ univ≤1)
    (hg0 : ∀ᵐ x ∂μ,x≤g₀) (hg1 : g₀≤g₁)
    (hgap : ∫⁻ x,survivorGap g₀ x ∂μ≤ENNReal.ofReal G)
    (hfreeze : ν univ≤∫⁻ x,gaussianReal 0 (heatVariance (s/6)) (Icc (-(g₁-x)) (g₁-x)) ∂μ)
    (mid final : ℝ→ℝ→ℝ≥0∞) (hz : 0≤z)
    (hMid : ∀ x y, mid x y≤ENNReal.ofReal (heatCeil (s/3)))
    (hLast : (∫⁻ y,final y z)≤gaussianReal 0 (heatVariance (s/3)) (Icc (-z) z)) :
    ∫⁻ x, (∫⁻ y,mid x y*final y z) ∂ν ≤
      ENNReal.ofReal (4*(G+C)*heatCeil (1/6)*(heatCeil (1/3))^2*z*s^(-(3/2:ℝ))) := by
  have hFirst0 := frozen_wall_first_mass (t := s/6)
    (by positivity) hC hG hg μ ν hm hg0 hg1 hgap hfreeze
  let A := 2*(G+C)*heatCeil (1/6)/heatCeil (1/3)
  have hA : 0≤A := by dsimp [A,heatCeil]; positivity
  have hCeil6 : heatCeil (s/6)=heatCeil (1/6)*(Real.sqrt s)⁻¹ := by
    unfold heatCeil
    rw [show 4*Real.pi*(s/6) = (4*Real.pi*(1/6))*s by ring,
      Real.sqrt_mul (by positivity),mul_inv]
  have hNZ : heatCeil (1/3)≠0 := by unfold heatCeil; positivity
  have hFirst : ν univ≤ENNReal.ofReal (A*heatCeil (s/3)) := by
    refine hFirst0.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [hCeil6,heatCeil_third hs]
    dsimp [A]
    field_simp
  refine (three_block_endpoint_bound ν mid final hA (show 0<s/3 by positivity) hz hFirst hMid hLast).trans_eq
    (congrArg ENNReal.ofReal ?_)
  rw [heatCeil_third hs,mul_pow,endpoint_inverse_power hs]
  dsimp [A]
  field_simp
  ring
end BBMConvergent
