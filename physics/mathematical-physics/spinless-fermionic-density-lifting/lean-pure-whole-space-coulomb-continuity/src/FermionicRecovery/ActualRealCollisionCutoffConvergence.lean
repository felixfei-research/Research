import FermionicRecovery.ActualSmoothCutoff
import FermionicRecovery.LiteralCollisionCutoffSlope
import FermionicRecovery.VanishingPhysicalCollisionMass

/-!
# True strong real-component cutoff convergence for the original state
The state/gradient errors are localized onto the shrinking physical
collision set. The squared derivative of the cutoff costs O(δ⁻²), and
the actual complex spinless collision probability is little-o of δ².
No generic pointwise collision trace or Hardy inequality is assumed.
-/
open MeasureTheory Filter Set Function
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1250000

variable {d n : ℕ}

theorem literal_actual_collision_ball_integral_tendsto_zero
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (f : PhysicalConfig d (n+1) → ℝ) (hf : Integrable f volume) (hf₀ : ∀ X, 0 ≤ f X) :
    Tendsto (fun k => ∫ X in actualCollisionBall (s k), f X) atTop (𝓝 0) := by
  have hT := actual_pair_cube_integral_tendsto_zero s hs f hf
  apply squeeze_zero (fun k => integral_nonneg hf₀) _ hT
  intro k
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hf₀)
    (Eventually.of_forall fun X hX => actualCollisionBall_subset_pairCube (s k) hX)

theorem literal_real_collision_cutoff_convergence
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    (v : PhysicalConfig d (n+1)) (u a : PhysicalConfig d (n+1) → ℝ)
    (hu : Measurable u) (ha : Measurable a) (ha₂ : Integrable (fun X => a X^2) volume)
    (huB : ∀ X, u X^2 ≤ complexConfigurationProbability ψ X)
    (hW : IsWeakDirectionalDerivative (μ := volume) v u a)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (c : ℕ → PhysicalConfig d (n+1) → ℝ) (γ C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ k, ContDiff ℝ ∞ (c k))
    (hcb : ∀ k X, |c k X| ≤ 1)
    (hSlope : ∀ k X, |fderiv ℝ (c k) X v| ≤ C/δ k)
    (hOff : ∀ k X, 2*δ k < collisionDistance X → c k X = γ ∧ fderiv ℝ (c k) X v = 0)
    (hNear : ∀ k X, |c k X-γ| ≤ 1) :
    (∀ k, Integrable (fun X => (c k X*u X)^2) volume) ∧
    Tendsto (fun k => ∫ X, (c k X*u X-γ*u X)^2) atTop (𝓝 0) ∧
    ∃ b : ℕ → PhysicalConfig d (n+1) → ℝ,
      (∀ k, b k = (fun X => c k X*a X+fderiv ℝ (c k) X v*u X) ∧ Measurable (b k) ∧
        Integrable (fun X => (b k X)^2) volume ∧
        IsWeakDirectionalDerivative (μ := volume) v (fun X => c k X*u X) (b k)) ∧
      Tendsto (fun k => ∫ X, (b k X-γ*a X)^2) atTop (𝓝 0) := by
  let S (k : ℕ) := actualCollisionBall (d := d) (n := n) (2*δ k)
  let P := complexConfigurationProbability ψ
  have hU₂ : Integrable (fun X => u X^2) volume := by
    apply hP.mono' (hu.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact huB X
  have hRadii : Tendsto (fun k => 2*δ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hδ₀
  have hSU := literal_actual_collision_ball_integral_tendsto_zero _ hRadii _ hU₂ (fun _ => sq_nonneg _)
  have hSA := literal_actual_collision_ball_integral_tendsto_zero _ hRadii _ ha₂ (fun _ => sq_nonneg _)
  have hSmall := literal_spinless_common_collision_mass_is_little_o_sq ψ q hψ hP hA hq δ hδ hδ₀
  have hSmallC : Tendsto (fun k => (C/δ k)^2*(∫ X in S k, P X)) atTop (𝓝 0) := by
    have hSmall' : Tendsto (fun k => C^2*((∫ X in S k, P X)/(δ k)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hSmall.const_mul (C^2)
    refine hSmall'.congr ?_
    intro k
    change C^2*((∫ X in S k, P X)/(δ k)^2) = (C/δ k)^2*(∫ X in S k, P X)
    rw [div_pow]
    ring
  have hOff' (k : ℕ) (X : PhysicalConfig d (n+1)) (hX : X ∉ S k) :
      c k X=γ ∧ fderiv ℝ (c k) X v=0 := hOff k X (lt_of_not_ge hX)
  have hC₂ (k : ℕ) : Integrable (fun X => (c k X*u X)^2) volume := by
    apply hU₂.mono' (((hc k).continuous.measurable.mul hu).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      have hSQ : c k X^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hcb k X)
      exact (mul_le_mul_of_nonneg_right hSQ (sq_nonneg _)).trans_eq (one_mul _)
  have hUD (k : ℕ) :
      (∫ X, (c k X*u X-γ*u X)^2) ≤ ∫ X in S k, u X^2 := by
    rw [← integral_indicator (actualCollisionBall_measurable (2*δ k))]
    have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hU₂
    have hL := (memLp_two_iff_integrable_sq (((hc k).continuous.measurable.mul hu).aestronglyMeasurable)).mpr
      (hC₂ k)
    apply integral_mono (hL.sub (hU.const_smul γ)).integrable_sq
      (hU₂.indicator (actualCollisionBall_measurable (2*δ k)))
    intro X
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hX : X∈S k
    · rw [indicator_of_mem hX,← sub_mul,mul_pow]
      have hSQ : (c k X-γ)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hNear k X)
      exact (mul_le_mul_of_nonneg_right hSQ (sq_nonneg _)).trans_eq (one_mul _)
    · rw [indicator_of_notMem hX,(hOff' k X hX).1,sub_self]
      norm_num
  refine ⟨hC₂,squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hUD hSU,?_⟩
  have hEach (k : ℕ) := actual_smooth_cutoff_control_local_kinetic v u a hu ha hU₂ ha₂ (c k)
    (hc k) (hcb k) (S k) (actualCollisionBall_measurable (2*δ k)) (C/δ k) γ
    (div_nonneg hC (hδ k).le) (hSlope k) (hOff' k) (hNear k) hW
  choose b hEq hbM hb₂ hbW hI using hEach
  refine ⟨b,fun k => ⟨hEq k,hbM k,hb₂ k,hbW k⟩,?_⟩
  have hDom : Tendsto (fun k => 2*((∫ X in S k, a X^2)+(C/δ k)^2*(∫ X in S k, P X)))
      atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero] using (hSA.add hSmallC).const_mul (2:ℝ)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ hDom
  intro k
  have hPI : (∫ X in S k, u X^2) ≤ ∫ X in S k, P X :=
    integral_mono hU₂.integrableOn hP.integrableOn huB
  exact (hI k).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hPI (sq_nonneg _)) _) (by norm_num))

end FermionicRecovery
