import RobinGraphSlopeReadout
import RobinBoundarySurplusExtremes
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1500000
theorem localized_surplus_weight_bounds (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (i:Fin 2) {g:ℝ→ℝ} {x C G:ℝ}
    (hC:0≤C) (hG:0≤G) (hg:|g x|≤G)
    (hW:1/2≤localizedWidth K β hβ x) (hD:|localizedGraphSlope K β hβ i x|≤C) :
    |localizedSurplusWeight K β hβ i g x|≤(C^2/2*G)*(β*alignedThickness K) ∧
      |localizedSurplusWeight K β hβ i g x|≤(C^2/2*G)*(4*(1+π/2)) := by
  let p:=β*alignedThickness K
  let d:=localizedGraphSlope K β hβ i x
  let q:=rationalSurplus (alignedThickness K/alignedLocalizationRadius K β) d
  let H:=localizedWidth K β hβ x
  have hp:0<p:=mul_pos hβ (aligned_thickness_spec K).2.1
  have hR:=rational_surplus_bound (alignedThickness K/alignedLocalizationRadius K β) d
  have hQ:q≤C^2/2:=hR.2.trans (div_le_div_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hD 2) (by norm_num))
  have hQ0:0≤q:=hR.1
  have hT:=moving_mode_endpoint_linear_bound hp hW
  have hCos:0≤cos (evenRoot (p*H/2)):=nonneg_of_mul_nonneg_right hT.1 hp
  by_cases hz:x∈localizedProjection K β hβ
  · unfold localizedSurplusWeight
    rw [indicator_of_mem hz]
    change |p*q*g x*cos (evenRoot (p*H/2))|≤_ ∧ _
    have hEq:|p*q*g x*cos (evenRoot (p*H/2))|=q*|g x| *(p*cos (evenRoot (p*H/2))):=by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_nonneg hQ0,abs_of_nonneg hCos];ring
    rw [hEq]
    have hQB:q*|g x|≤C^2/2*G:=mul_le_mul hQ hg (abs_nonneg _) (by positivity)
    constructor
    · apply mul_le_mul hQB _ hT.1 (by positivity)
      exact mul_le_of_le_one_right hp.le (cos_le_one _)
    · exact mul_le_mul hQB hT.2 hT.1 (by positivity)
  · simp [localizedSurplusWeight,hz]
    constructor <;> positivity
theorem localized_surplus_weight_finite_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n) (i:Fin 2)
    (g:ℝ→ℝ) (x a p:ℝ)
    (hP:Tendsto (fun n=>β n*alignedThickness (K n)) atTop (𝓝 p))
    (hρ:Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0))
    (hD:Tendsto (fun n=>localizedGraphSlope (K n) (β n) (hβ n) i x) atTop (𝓝 a))
    (hW:Tendsto (fun n=>localizedWidth (K n) (β n) (hβ n) x) atTop (𝓝 1))
    (hS:∀ᶠ n in atTop,x∈localizedProjection (K n) (β n) (hβ n)) :
    Tendsto (fun n=>localizedSurplusWeight (K n) (β n) (hβ n) i g x) atTop
      (𝓝 (p*(a^2/2)*cos (evenRoot (p/2))*g x)) := by
  have hR:=rational_surplus_limit hρ hD
  have hC:=continuous_cos.continuousAt.tendsto.comp (even_root_continuous_all.continuousAt.tendsto.comp ((hP.mul hW).div_const 2))
  have H:=((hP.mul hR).mul_const (g x)).mul hC
  have H':Tendsto (fun n=>β n*alignedThickness (K n)*rationalSurplus (alignedThickness (K n)/alignedLocalizationRadius (K n) (β n))
    (localizedGraphSlope (K n) (β n) (hβ n) i x)*g x*cos (evenRoot (β n*alignedThickness (K n)*localizedWidth (K n) (β n) (hβ n) x/2)))
      atTop (𝓝 (p*(a^2/2)*cos (evenRoot (p/2))*g x)):=by convert H using 1 <;> simp <;> ring
  apply H'.congr'
  filter_upwards [hS] with n hn
  unfold localizedSurplusWeight
  rw [indicator_of_mem hn]
#print axioms localized_surplus_weight_bounds
#print axioms localized_surplus_weight_finite_limit
end RobinFull
