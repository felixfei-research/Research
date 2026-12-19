import HardyPhysicalTheorem
open Set MeasureTheory
namespace HardyShortTime
noncomputable def higherKernelAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Ω → ℝ) : ℝ :=
  (∫ ω,Real.exp (A ω) ∂μ)-1-(∫ ω,A ω ∂μ)

/-- Join the actual FK higher-chaos kernel to its inverse-fourth-power
envelope on the whole halo, including the intermediate radii. -/
theorem higher_kernel_far_and_middle {Ω Γ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ) [IsProbabilityMeasure ν]
    (A : Ω → ℝ) (hit : Set Ω) (hHit : MeasurableSet hit)
    (P M : Ω → ℝ) (G : Ω → Γ → E) (z : Ω → E)
    {a B C c D r : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c)
    (hr : 1 ≤ r) (hD : 0 ≤ D)
    (hA0 : ∀ ω, 0 ≤ A ω)
    (hA : Integrable A μ) (hE : Integrable (fun ω => Real.exp (A ω)) μ)
    (hwhole : (∫ ω,Real.exp (A ω) ∂μ) ≤ D*(1+(r^a)⁻¹))
    (htail : max 2 (2*a) ≤ r →
      (∀ ω ∉ hit,A ω ≤ 4*a^2/r^2) ∧
      (∀ ω ∈ hit,1 ≤ ‖z ω‖) ∧ (∀ ω ∈ hit,P ω ≤ 1) ∧
      (∀ ω ∈ hit, Integrable (fun γ => ‖G ω γ‖^a) ν) ∧
      (∀ ω ∈ hit, Integrable (fun γ => ‖z ω+G ω γ‖^a) ν) ∧
      (∀ ω ∈ hit,(∫ γ,‖G ω γ‖^a ∂ν) ≤ B) ∧
      (∀ ω ∈ hit,M ω = (‖z ω‖^a)⁻¹*(∫ γ,‖z ω+G ω γ‖^a ∂ν)) ∧
      ((∫ ω in hit,Real.exp (A ω) ∂μ) = ∫ ω in hit,Real.exp (P ω)*M ω ∂μ) ∧
      IntegrableOn (fun ω => Real.exp (P ω)*M ω) hit μ ∧
      μ.real hit ≤ C*Real.exp (-(c*r^2))) :
    higherKernelAt μ A ≤
      (2*D*(max 2 (2*a))^4 + 16*a^4+2*(Real.exp 1*(2^a*(1+B)))*C/c^2)/r^4 := by
  let R₀ := max 2 (2*a)
  let K : ℝ := Real.exp 1*(2^a*(1+B))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr0 : 0 < r := by linarith
  by_cases hb : R₀ ≤ r
  · obtain ⟨hno,hz,hp,hG,hZ,hGB,hbes,hm,hint,hmax⟩ := htail hb
    have hMark := stopped_ground_transform_bound μ ν A P M G z hit hHit ha hB
      hz hp hG hZ hGB hbes hm hint
    have hPre : 4*a^2/r^2 ≤ 1 := by
      apply (div_le_one (by positivity : 0 < r^2)).2
      have hR : 2*a ≤ r := (le_max_right 2 (2*a)).trans hb
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ r+2*a by positivity)]
    have hh := (far_higher_chaos_tail μ A hit hHit hA hE hr0 hPre hc hC hK hA0 hno hMark hmax).2
    unfold higherKernelAt
    refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hD0 : 0 ≤ 2*D*R₀^4 := by positivity
    linarith
  · have hab : 1 ≤ r^a := by simpa using Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num) hr ha.le
    have hInv : (r^a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hab
    have hm : higherKernelAt μ A ≤ 2*D := by
      unfold higherKernelAt
      have hi : 0 ≤ ∫ ω, A ω ∂μ := integral_nonneg hA0
      linarith [hi, mul_le_mul_of_nonneg_left hInv hD]
    refine hm.trans ((le_div_iff₀ (by positivity : 0 < r^4)).2 ?_)
    have hsmall : r^4 ≤ R₀^4 := pow_le_pow_left₀ hr0.le (lt_of_not_ge hb).le _
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*D by positivity)
    have ha4 : 0 ≤ 16*a^4 := by positivity
    have hkc : 0 ≤ 2*K*C/c^2 := by positivity
    linarith
end HardyShortTime
