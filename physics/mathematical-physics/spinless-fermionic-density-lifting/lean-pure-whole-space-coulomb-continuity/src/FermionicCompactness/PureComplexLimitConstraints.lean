import FermionicCompactness.ActualComplexPureCompactness
import FermionicCompactness.StrongPowerAndAEClosure

/-!
# Literal constraints survive the true strong complex limit

Subsequence antisymmetry holds almost everywhere by permutation invariance
of the actual configuration volume. The density limit is the true one-body
marginal; its exact identification follows from the L¹ contraction and
strong root convergence. No limiting state is supplied.
-/
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 850000

variable {d n : ℕ}

private theorem permutationConfig_preserving (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (fun X : PhysicalConfig d n => X ∘ σ)
      (volume : Measure (PhysicalConfig d n)) volume := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => PhysicalPoint d) σ.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => PhysicalPoint d) σ.symm
  have hEq : (fun X : PhysicalConfig d n => E X) = fun X => X ∘ σ := by
    funext X j
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm
      (β := fun _ : Fin (n+1) => PhysicalPoint d) X (σ j)
    simpa only [E, Equiv.symm_apply_apply, Function.comp_apply] using h
  rw [← hEq]
  exact hE

theorem complex_spinless_sign_closed_under_ae_limit
    (u : ℕ → PhysicalConfig d n → ℂ) (v : PhysicalConfig d n → ℂ)
    (hPerm : ∀ k, complexSpinlessAntisymmetric (u k))
    (hAE : ∀ᵐ X ∂volume, Tendsto (fun k => u k X) atTop (𝓝 (v X))) :
    complexSpinlessAntisymmetric v := by
  intro σ
  let a := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hComp := (permutationConfig_preserving (d := d) σ).quasiMeasurePreserving.ae hAE
  have hAll : ∀ᵐ X : PhysicalConfig d n ∂volume, ∀ k, u k (X ∘ σ) = a*u k X :=
    ae_all_iff.mpr (fun k => hPerm k σ)
  filter_upwards [hAE, hComp, hAll] with X hX hCX hAll
  exact tendsto_nhds_unique hCX ((hX.const_mul a).congr (fun k => (hAll k).symm))

theorem actual_complex_power_memLp
    (u : PhysicalConfig d n → ℂ) (hu : Measurable u)
    (hI : Integrable (complexConfigurationProbability u) volume) :
    MemLp u 2 (volume : Measure (PhysicalConfig d n)) := by
  change Integrable (fun X => Complex.normSq (u X)) volume at hI
  exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
    (by simpa only [Complex.normSq_eq_norm_sq] using hI)

theorem literal_density_of_strong_complex_and_root_limits
    (u : ℕ → PhysicalConfig d n → ℂ) (ψ : PhysicalConfig d n → ℂ)
    (hu : ∀ k, Measurable (u k)) (hψ : Measurable ψ)
    (hUI : ∀ k, Integrable (complexConfigurationProbability (u k)) volume)
    (hψI : Integrable (complexConfigurationProbability ψ) volume)
    (hUConv : Tendsto (fun k => ∫ X, Complex.normSq (u k X-ψ X)) atTop (𝓝 0))
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (ha : ∀ k, Measurable (a k)) (ha₀ : Measurable a₀)
    (haI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (haI₀ : Integrable (fun x => (a₀ x)^2) volume)
    (hAConv : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0))
    (hρ : ∀ k, actualComplexPhysicalDensity (u k) =ᵐ[volume] fun x => a k x^2)
    (M B : ℝ)
    (hM : ∀ k, (∫ X, complexConfigurationProbability (u k) X) ≤ M)
    (hB : ∀ k, (∫ x, (a k x)^2) ≤ B) :
    actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a₀ x^2) := by
  let P (k : ℕ) := complexConfigurationProbability (u k)
  let P₀ := complexConfigurationProbability ψ
  let ρ (k : ℕ) := actualComplexPhysicalDensity (u k)
  let ρ₀ := actualComplexPhysicalDensity ψ
  let p (k : ℕ) (x : PhysicalPoint d) := a k x^2
  let p₀ (x : PhysicalPoint d) := a₀ x^2
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  have hρI (k : ℕ) : Integrable (ρ k) volume := by
    change Integrable (fun x => N * firstMarginalIntensity volume (P k) x) volume
    exact (actual_first_marginal_integrable volume (P k) (hUI k)).const_mul N
  have hρI₀ : Integrable ρ₀ volume := by
    change Integrable (fun x => N * firstMarginalIntensity volume P₀ x) volume
    exact (actual_first_marginal_integrable volume P₀ hψI).const_mul N
  have hUL1 : Tendsto (fun k => ∫ X, |P k X-P₀ X|) atTop (𝓝 0) := by
    simpa only [P,P₀,complexConfigurationProbability,Complex.normSq_eq_norm_sq] using
      (actual_L2_limit_power_L1 u ψ (fun k => actual_complex_power_memLp _ (hu k) (hUI k))
        (actual_complex_power_memLp _ hψ hψI) (by simpa only [Complex.normSq_eq_norm_sq] using hUConv)
        M (by simpa only [complexConfigurationProbability,Complex.normSq_eq_norm_sq] using hM))
  have hAL1 : Tendsto (fun k => ∫ x, |p k x-p₀ x|) atTop (𝓝 0) := by
    simpa only [p,p₀,Real.norm_eq_abs,sq_abs] using
      (actual_L2_limit_power_L1 a a₀ (fun k => (memLp_two_iff_integrable_sq (ha k).aestronglyMeasurable).mpr (haI k))
        ((memLp_two_iff_integrable_sq ha₀.aestronglyMeasurable).mpr haI₀)
        (by simpa only [Real.norm_eq_abs,sq_abs] using hAConv)
        B (by simpa only [Real.norm_eq_abs,sq_abs] using hB))
  have hρMass : (∫ x, |ρ₀ x-p₀ x|) ≤ 0 := by
    have hVanish : Tendsto (fun k => N * (∫ X, |P k X-P₀ X|) + (∫ x, |p k x-p₀ x|)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (hUL1.const_mul N).add hAL1
    apply ge_of_tendsto' hVanish
    intro k
    have hDiff₀ := (hρI₀.sub haI₀).abs
    have hDiff₁ := ((hρI k).sub hρI₀).abs
    have hDiff₂ := ((haI k).sub haI₀).abs
    calc
      _ ≤ ∫ x, |ρ k x-ρ₀ x|+|p k x-p₀ x| := by
        apply integral_mono_ae hDiff₀ (hDiff₁.add hDiff₂)
        filter_upwards [hρ k] with x hx
        change ρ k x = p k x at hx
        change |ρ₀ x-p₀ x| ≤ |ρ k x-ρ₀ x|+|p k x-p₀ x|
        rw [← hx, abs_sub_comm (ρ k x) (ρ₀ x)]
        exact abs_sub_le _ _ _
      _ = (∫ x, |ρ k x-ρ₀ x|)+(∫ x, |p k x-p₀ x|) := integral_add hDiff₁ hDiff₂
      _ ≤ _ := by
        have hOne : (∫ x, |ρ k x-ρ₀ x|) ≤ N * (∫ X, |P k X-P₀ X|) :=
          actual_one_body_marginal_L1_difference_bound volume (P k) P₀ (hUI k) hψI
        exact add_le_add_right hOne _
  have hVal : (∫ x, |ρ₀ x-p₀ x|) = 0 :=
    le_antisymm hρMass (integral_nonneg fun _ => abs_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    (hρI₀.sub haI₀).abs).mp hVal
  filter_upwards [hAE] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

end FermionicCompactness
