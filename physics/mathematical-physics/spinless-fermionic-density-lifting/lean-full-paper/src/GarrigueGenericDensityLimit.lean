import GarrigueColumnPurificationOnto
import FermionicCompactness.PureComplexLimitConstraints

set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open FermionicCompactness
variable {d n:ℕ} {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_Hilbert_density_limit
    (u:ℕ→PhysicalConfig d n→E) (ψ:PhysicalConfig d n→E)
    (hu:∀ k,MemLp (u k) 2 volume) (hψ:MemLp ψ 2 volume)
    (hUConv:Tendsto (fun k=>∫ X,‖u k X-ψ X‖^2) atTop (𝓝 0))
    (a:ℕ→PhysicalPoint d→ℝ) (a₀:PhysicalPoint d→ℝ)
    (ha:∀ k,Measurable (a k)) (ha₀:Measurable a₀)
    (haI:∀ k,Integrable (fun x=>(a k x)^2) volume) (haI₀:Integrable (fun x=>a₀ x^2) volume)
    (hAConv:Tendsto (fun k=>∫ x,(a k x-a₀ x)^2) atTop (𝓝 0))
    (hρ:∀ k,physicalOneBodyIntensity volume (fun X=>‖u k X‖^2)=ᵐ[volume] fun x=>a k x^2)
    (M B:ℝ) (hM:∀ k,(∫ X,‖u k X‖^2)≤M) (hB:∀ k,(∫ x,(a k x)^2)≤B) :
    physicalOneBodyIntensity volume (fun X=>‖ψ X‖^2)=ᵐ[volume] fun x=>a₀ x^2 := by
  let P (k:ℕ) (X:PhysicalConfig d n):=‖u k X‖^2
  let P₀ (X:PhysicalConfig d n):=‖ψ X‖^2
  let ρ (k:ℕ):=physicalOneBodyIntensity volume (P k)
  let ρ₀:=physicalOneBodyIntensity volume P₀
  let p (k:ℕ) (x:PhysicalPoint d):=a k x^2
  let p₀ (x:PhysicalPoint d):=a₀ x^2
  let N:ℝ:=((n+1:ℕ):ℝ)
  have hUI k:Integrable (P k) volume:=(memLp_two_iff_integrable_sq_norm (hu k).aestronglyMeasurable).mp (hu k)
  have hψI:Integrable P₀ volume:=(memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
  have hρI (k:ℕ):Integrable (ρ k) volume := by
    change Integrable (fun x=>N*firstMarginalIntensity volume (P k) x) volume
    exact (actual_first_marginal_integrable volume (P k) (hUI k)).const_mul N
  have hρI₀:Integrable ρ₀ volume := by
    change Integrable (fun x=>N*firstMarginalIntensity volume P₀ x) volume
    exact (actual_first_marginal_integrable volume P₀ hψI).const_mul N
  have hUL1:Tendsto (fun k=>∫ X,|P k X-P₀ X|) atTop (𝓝 0) :=
    actual_L2_limit_power_L1 u ψ hu hψ hUConv M hM
  have hAL1:Tendsto (fun k=>∫ x,|p k x-p₀ x|) atTop (𝓝 0) := by
    simpa only [p,p₀,Real.norm_eq_abs,sq_abs] using
      (actual_L2_limit_power_L1 a a₀ (fun k=>(memLp_two_iff_integrable_sq (ha k).aestronglyMeasurable).mpr (haI k))
       ((memLp_two_iff_integrable_sq ha₀.aestronglyMeasurable).mpr haI₀)
       (by simpa only [Real.norm_eq_abs,sq_abs] using hAConv) B (by simpa only [Real.norm_eq_abs,sq_abs] using hB))
  have hρMass:(∫ x,|ρ₀ x-p₀ x|)≤0 := by
    have hVanish:Tendsto (fun k=>N*(∫ X,|P k X-P₀ X|)+(∫ x,|p k x-p₀ x|)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (hUL1.const_mul N).add hAL1
    apply ge_of_tendsto' hVanish
    intro k
    have hDiff₀:=(hρI₀.sub haI₀).abs
    have hDiff₁:=((hρI k).sub hρI₀).abs
    have hDiff₂:=((haI k).sub haI₀).abs
    calc
      _≤∫ x,|ρ k x-ρ₀ x|+|p k x-p₀ x| := by
        apply integral_mono_ae hDiff₀ (hDiff₁.add hDiff₂)
        filter_upwards [hρ k] with x hx
        change ρ k x=p k x at hx
        change |ρ₀ x-p₀ x|≤|ρ k x-ρ₀ x|+|p k x-p₀ x|
        rw [←hx,abs_sub_comm (ρ k x) (ρ₀ x)]
        exact abs_sub_le _ _ _
      _=(∫ x,|ρ k x-ρ₀ x|)+(∫ x,|p k x-p₀ x|):=integral_add hDiff₁ hDiff₂
      _≤_:=add_le_add_right (actual_one_body_marginal_L1_difference_bound volume (P k) P₀ (hUI k) hψI) _
  have hVal:(∫ x,|ρ₀ x-p₀ x|)=0:=le_antisymm hρMass (integral_nonneg fun _=>abs_nonneg _)
  have hAE:=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _) (hρI₀.sub haI₀).abs).mp hVal
  filter_upwards [hAE] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

#print axioms actual_Hilbert_density_limit
end GarrigueFull
