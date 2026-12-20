import FermionicCompactness.ActualComplexPureCompactness
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Literal weighted spread of a one-body factor into the true complex state
The bound for a masked real/imaginary part uses the original state's
exact physical marginal, not a supplied masked-state marginal or
independence of electron positions. A true label permutation moves the
selected particle to the first slot, and the volume-exact first-particle
Fubini chart gives the exact factor 1/(n+1).
-/
open MeasureTheory Set Filter Function
namespace FermionicRecovery
open FermionicCompactness
set_option maxHeartbeats 1050000

variable {d n : ℕ}

theorem literal_weighted_physical_particle_integral
    (ψ : PhysicalConfig d n → ℂ)
    (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (a : PhysicalPoint d → ℝ) (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (j : Fin (n+1)) (w : PhysicalPoint d → ℝ) (hw : Measurable w)
    (B : ℝ) (hB : ∀ x, |w x| ≤ B) :
    Integrable (fun X => w (X j)*complexConfigurationProbability ψ X) volume ∧
    (∫ X, w (X j)*complexConfigurationProbability ψ X) =
      (∫ x, w x*(a x)^2)/((n+1:ℕ):ℝ) := by
  let U := complexConfigurationProbability ψ
  let F (j : Fin (n+1)) (X : PhysicalConfig d n) := w (X j)*U X
  have hF (j : Fin (n+1)) : Integrable (F j) volume := by
    apply (hI.const_mul B).mono'
      (((hw.comp (measurable_pi_apply j)).aestronglyMeasurable).mul hI.aestronglyMeasurable)
    exact Eventually.of_forall fun X => by
      change ‖w (X j)*U X‖ ≤ B*U X
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hB _) (Complex.normSq_nonneg _)
  refine ⟨hF j,?_⟩
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 j
  let R : PhysicalConfig d n ≃ᵐ PhysicalConfig d n :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => PhysicalPoint d) σ.symm
  have hR : MeasurePreserving R (volume : Measure (PhysicalConfig d n)) volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => PhysicalPoint d) σ.symm
  have hRX (X : PhysicalConfig d n) : R X = X ∘ σ := by
    funext k
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm
      (β := fun _ : Fin (n+1) => PhysicalPoint d) X (σ k)
    simpa only [R,Equiv.symm_apply_apply,Function.comp_apply] using h
  have hFR : (F 0 ∘ R) =ᵐ[volume] F j := by
    filter_upwards [complexConfigurationProbability_permute ψ hPerm σ] with X hX
    change w (R X 0)*U (R X) = w (X j)*U X
    change U (X ∘ σ) = U X at hX
    have hσ : σ 0 = j := Equiv.swap_apply_left _ _
    calc
      _ = w (X (σ 0))*U (X ∘ σ) := by simp only [hRX,Function.comp_apply]
      _ = _ := by rw [hσ,hX]
  have hJ : (∫ X, F j X) = ∫ X, F 0 X :=
    (integral_congr_ae hFR.symm).trans (hR.integral_comp' (F 0))
  let T : (PhysicalPoint d × (Fin n → PhysicalPoint d)) ≃ᵐ PhysicalConfig d n :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm
  let ν : Measure (Fin n → PhysicalPoint d) := volume
  have hT : MeasurePreserving T (volume.prod ν) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d)
      (0 : Fin (n+1))).symm _
  have hTX (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) : T z = Fin.cons z.1 z.2 := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [T,MeasurableEquiv.piFinSuccAbove]
  have hF0 := hT.integrable_comp_of_integrable (hF 0)
  have hbody (x : PhysicalPoint d) :
      (∫ y, (F 0 ∘ T) (x,y) ∂ν) = w x * firstMarginalIntensity volume U x := by
    simp only [F,Function.comp_apply,hTX,Fin.cons_zero,firstMarginalIntensity,ν,volume_pi]
    rw [integral_const_mul]
  have hPos : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  change (∫ X, F j X) = _
  calc
    _ = ∫ X, F 0 X := hJ
    _ = ∫ z, (F 0 ∘ T) z ∂(volume.prod ν) := (hT.integral_comp' (F 0)).symm
    _ = ∫ x, ∫ y, (F 0 ∘ T) (x,y) ∂ν := integral_prod _ hF0
    _ = ∫ x, w x*firstMarginalIntensity volume U x := integral_congr_ae (Eventually.of_forall hbody)
    _ = (∫ x, w x*(a x)^2)/((n+1:ℕ):ℝ) := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [hρ] with x hX
      change ((n+1:ℕ):ℝ)*firstMarginalIntensity volume U x = a x^2 at hX
      rw [← hX]
      field_simp [hPos.ne']

theorem literal_weighted_masked_real_square_le
    (ψ : PhysicalConfig d n → ℂ)
    (hI : Integrable (complexConfigurationProbability ψ) volume)
    (hPerm : complexSpinlessAntisymmetric ψ)
    (a : PhysicalPoint d → ℝ) (hρ : actualComplexPhysicalDensity ψ =ᵐ[volume] (fun x => a x^2))
    (u : PhysicalConfig d n → ℝ) (hu : Measurable u)
    (hU : ∀ X, (u X)^2 ≤ complexConfigurationProbability ψ X)
    (j : Fin (n+1)) (w : PhysicalPoint d → ℝ) (hw : Measurable w)
    (B : ℝ) (hB : ∀ x, |w x| ≤ B) :
    Integrable (fun X => (w (X j)*u X)^2) volume ∧
    (∫ X, (w (X j)*u X)^2) ≤ (∫ x, (w x*a x)^2)/((n+1:ℕ):ℝ) := by
  have hW (x : PhysicalPoint d) : |w x^2| ≤ B^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hB₀ : 0 ≤ B := (abs_nonneg (w x)).trans (hB x)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB₀).mpr (hB x)
  obtain ⟨hIW,hEW⟩ := literal_weighted_physical_particle_integral ψ hI hPerm a hρ j
    (fun x => w x^2) (hw.pow_const 2) (B^2) hW
  have hPoint (X : PhysicalConfig d n) :
      (w (X j)*u X)^2 ≤ w (X j)^2*complexConfigurationProbability ψ X := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hU X) (sq_nonneg _)
  have hIL : Integrable (fun X => (w (X j)*u X)^2) volume := by
    apply hIW.mono' (((hw.comp (measurable_pi_apply j)).mul hu).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint X
  exact ⟨hIL,(integral_mono hIL hIW hPoint).trans_eq (by simpa only [← mul_pow] using hEW)⟩

end FermionicRecovery
