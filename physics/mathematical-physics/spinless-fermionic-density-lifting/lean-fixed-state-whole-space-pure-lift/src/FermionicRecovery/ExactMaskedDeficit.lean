import FermionicRecovery.PhysicalDeficitFisher

/-!
# Actual density of the lost disjoint gate factors
The scalar slack and the finite configuration-space lost amplitudes
sum exactly to target minus retained first marginal. This is a conditional
identity on genuine integrations, not a bound for a formal density
surrogate. The first particle's mask is separated from the other gates
so that only it is differentiated in the corresponding Fisher estimate.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators
namespace FermionicRecovery
set_option maxHeartbeats 950000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

noncomputable def gatePrefix (g : ℕ → X × Y → ℝ) (k : ℕ) (z : X × Y) : ℝ :=
  ∏ i ∈ Finset.range k, g i z

theorem exact_squared_gate_telescope (g e : ℕ → X × Y → ℝ)
    (hG : ∀ i z, g i z^2+e i z^2=1) (k : ℕ) (z : X × Y) :
    (gatePrefix g k z)^2 +
      ∑ j ∈ Finset.range k, (gatePrefix g j z * e j z)^2 = 1 := by
  induction k with
  | zero => simp [gatePrefix]
  | succ k ih =>
    rw [show gatePrefix g (k+1) z = gatePrefix g k z * g k z by
      unfold gatePrefix; rw [Finset.prod_range_succ], Finset.sum_range_succ]
    simp only [mul_pow]
    calc
      _ = (gatePrefix g k z)^2*(g k z^2+e k z^2)+
        ∑ j ∈ Finset.range k, (gatePrefix g j z * e j z)^2 := by ring
      _ = _ := by simpa only [hG,mul_one] using ih

noncomputable def keptGateAmplitude
    (u : X × Y → ℂ) (θ : X → ℝ) (g : ℕ → X × Y → ℝ) (k : ℕ) (z : X × Y) : ℂ :=
  ((θ z.1 * gatePrefix g k z : ℝ) : ℂ) * u z

noncomputable def lostGateAmplitude
    (u : X × Y → ℂ) (θ : X → ℝ) (g e : ℕ → X × Y → ℝ) (j : ℕ) (z : X × Y) : ℂ :=
  ((θ z.1 * gatePrefix g j z * e j z : ℝ) : ℂ) * u z

private theorem real_gate_norm_sq (c : ℝ) (q : ℂ) :
    Complex.normSq ((c:ℂ)*q) = c^2*Complex.normSq q := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal,pow_two]

theorem actual_kept_and_lost_probability_identity (u : X × Y → ℂ)
    (θ : X → ℝ) (g e : ℕ → X × Y → ℝ) (hG : ∀ j z, g j z^2+e j z^2=1)
    (k : ℕ) (z : X × Y) :
    Complex.normSq (keptGateAmplitude u θ g k z) +
      ∑ j ∈ Finset.range k, Complex.normSq (lostGateAmplitude u θ g e j z) =
      θ z.1^2*Complex.normSq (u z) := by
  simp only [keptGateAmplitude,lostGateAmplitude,real_gate_norm_sq]
  have hTel := exact_squared_gate_telescope g e hG k z
  calc
    _ = (θ z.1^2*Complex.normSq (u z))*
      ((gatePrefix g k z)^2 + ∑ j ∈ Finset.range k, (gatePrefix g j z*e j z)^2) := by
      rw [mul_add, Finset.mul_sum, mul_pow]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hTel,mul_one]

private theorem gatePrefix_sq_le_one
    (g e : ℕ → X × Y → ℝ) (hG : ∀ j z, g j z^2+e j z^2=1)
    (k : ℕ) (z : X × Y) : (gatePrefix g k z)^2 ≤ 1 := by
  induction k with
  | zero => simp [gatePrefix]
  | succ k ih =>
    rw [show gatePrefix g (k+1) z = gatePrefix g k z*g k z by
      unfold gatePrefix; rw [Finset.prod_range_succ],mul_pow]
    have hOne : g k z^2 ≤ 1 := by linarith only [hG k z,sq_nonneg (e k z)]
    exact mul_le_one₀ ih (sq_nonneg _) hOne

private theorem gatePrefix_measurable
    (g : ℕ → X × Y → ℝ) (hg : ∀ j, Measurable (g j)) (k : ℕ) :
    Measurable (gatePrefix g k) := by
  induction k with
  | zero => simpa only [gatePrefix,Finset.range_zero,Finset.prod_empty] using
      (measurable_const : Measurable (fun _ : X × Y => (1:ℝ)))
  | succ k ih =>
    have hStep : gatePrefix g (k+1) = fun z => gatePrefix g k z * g k z := by
      funext z
      unfold gatePrefix
      rw [Finset.prod_range_succ]
    rw [hStep]
    exact ih.mul (hg k)

theorem actual_integrated_deficit_split
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (u : X × Y → ℂ) (hu : Measurable u) (hu₂ : Integrable (fun z => Complex.normSq (u z)) (μ.prod ν))
    (θ slack target : X → ℝ) (hθM : Measurable θ) (hθ : ∀ x, |θ x|≤1)
    (g e : ℕ → X × Y → ℝ) (hg : ∀ j, Measurable (g j)) (he : ∀ j, Measurable (e j))
    (hG : ∀ j z, g j z^2+e j z^2=1)
    (hBase : ∀ᵐ x ∂μ, slack x^2 + θ x^2*(∫ y, Complex.normSq (u (x,y)) ∂ν) = target x^2)
    (k : ℕ) :
    ∀ᵐ x ∂μ, (∫ y, Complex.normSq (keptGateAmplitude u θ g k (x,y)) ∂ν) +
        (slack x^2 +
          ∑ j ∈ Finset.range k, ∫ y, Complex.normSq (lostGateAmplitude u θ g e j (x,y)) ∂ν) =
      target x^2 := by
  let P (z : X × Y) := Complex.normSq (u z)
  let A (z : X × Y) := Complex.normSq (keptGateAmplitude u θ g k z)
  let B (j : ℕ) (z : X × Y) := Complex.normSq (lostGateAmplitude u θ g e j z)
  have hA_M : Measurable A := Complex.continuous_normSq.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ((hθM.comp measurable_fst).mul
      (gatePrefix_measurable g hg k))).mul hu)
  have hB_M (j : ℕ) : Measurable (B j) := Complex.continuous_normSq.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (((hθM.comp measurable_fst).mul
      (gatePrefix_measurable g hg j)).mul (he j))).mul hu)
  have hθ₂ (x : X) : θ x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using ((sq_le_sq₀ (abs_nonneg (θ x)) zero_le_one).mpr (hθ x))
  have hA : Integrable A (μ.prod ν) := by
    apply hu₂.mono' hA_M.aestronglyMeasurable
    exact Eventually.of_forall (fun z => by
      change ‖Complex.normSq (keptGateAmplitude u θ g k z)‖ ≤ Complex.normSq (u z)
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg _),keptGateAmplitude,real_gate_norm_sq,mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_one₀ (hθ₂ z.1) (sq_nonneg _) (gatePrefix_sq_le_one g e hG k z)) (Complex.normSq_nonneg _))
  have hB (j : ℕ) : Integrable (B j) (μ.prod ν) := by
    apply hu₂.mono' (hB_M j).aestronglyMeasurable
    exact Eventually.of_forall (fun z => by
      have he₂ : e j z^2 ≤ 1 := by linarith only [hG j z,sq_nonneg (g j z)]
      change ‖Complex.normSq (lostGateAmplitude u θ g e j z)‖ ≤ Complex.normSq (u z)
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg _),lostGateAmplitude,real_gate_norm_sq,mul_pow,mul_pow]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_one₀ (mul_le_one₀ (hθ₂ z.1) (sq_nonneg _) (gatePrefix_sq_le_one g e hG j z))
          (sq_nonneg _) he₂) (Complex.normSq_nonneg _))
  have hForAll : ∀ᵐ x ∂μ, ∀ j : ℕ, Integrable (fun y => B j (x,y)) ν :=
    ae_all_iff.mpr (fun j => (hB j).prod_right_ae)
  filter_upwards [hBase,hA.prod_right_ae,hForAll] with x hx hAX hBX
  have hBXsum : Integrable (fun y => ∑ j ∈ Finset.range k, B j (x,y)) ν :=
    integrable_finset_sum _ (fun j _ => hBX j)
  have hSeq : (∫ y, A (x,y) ∂ν) + (∑ j ∈ Finset.range k, ∫ y, B j (x,y) ∂ν) =
      θ x^2*(∫ y, P (x,y) ∂ν) := by
    rw [← integral_finset_sum _ (fun j _ => hBX j),← integral_add hAX hBXsum,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun y => actual_kept_and_lost_probability_identity
      u θ g e hG k (x,y)))
  change (∫ y, A (x,y) ∂ν)+(slack x^2+∑ j ∈ Finset.range k, ∫ y, B j (x,y) ∂ν) = target x^2
  change slack x^2+θ x^2*(∫ y, P (x,y) ∂ν) = target x^2 at hx
  linarith only [hSeq,hx]

end FermionicRecovery
