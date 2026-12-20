import FermionicReservoir.WeakKineticFromPairing
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Literal weak multiplication by a smooth supported cutoff
Pull the genuine compact test back by multiplying it by the actual
smooth cutoff. The derivative term is not assumed: the test calculation
gives it explicitly. If the cutoff matches a constant off a restriction
set, the full error is charged only to the original derivative and
wavefunction mass on that set.
-/
open MeasureTheory Set Filter
open scoped ContDiff
namespace FermionicRecovery
open FermionicReservoir
set_option maxHeartbeats 900000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private theorem smoothTest_memLp_two {φ : X → ℝ} (hC : Continuous φ) (hK : HasCompactSupport φ) :
    MemLp φ 2 μ :=
  (memLp_two_iff_integrable_sq hC.aestronglyMeasurable).mpr
    ((hC.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hK.mul_right))

private theorem bounded_real_weight_memLp_two (c a : X → ℝ) (hc : Measurable c) (ha : Measurable a)
    (ha₂ : Integrable (fun x => a x^2) μ) (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, |c x|≤M) :
    MemLp (fun x => c x*a x) 2 μ := by
  apply (memLp_two_iff_integrable_sq (hc.mul ha).aestronglyMeasurable).mpr
  refine (ha₂.const_mul (M^2)).mono' ((hc.mul ha).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  change ‖(c x*a x)^2‖ ≤ M^2*a x^2
  rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
  have hSq : c x^2 ≤ M^2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hM).mpr (hBound x))
  exact mul_le_mul_of_nonneg_right hSq (sq_nonneg _)

theorem genuine_weak_smooth_multiplier
    (v : X) (u a : X → ℝ) (hu : MemLp u 2 μ)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c)
    (hCA : MemLp (fun x => c x*a x) 2 μ)
    (hDCU : MemLp (fun x => fderiv ℝ c x v * u x) 2 μ)
    (hWeak : IsWeakDirectionalDerivative (μ := μ) v u a) :
    IsWeakDirectionalDerivative (μ := μ) v
      (fun x => c x*u x) (fun x => c x*a x+ fderiv ℝ c x v*u x) := by
  intro φ hφ hK
  let P (x : X) := fderiv ℝ φ x v * (c x*u x)
  let Q (x : X) := fderiv ℝ c x v * u x
  have hφL : MemLp φ 2 μ := smoothTest_memLp_two hφ.continuous hK
  have hPC : Continuous (fun x => fderiv ℝ φ x v*c x) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul hc.continuous
  have hPK : HasCompactSupport (fun x => fderiv ℝ φ x v*c x) := (hK.fderiv_apply ℝ v).mul_right
  have hPL : MemLp (fun x => fderiv ℝ φ x v*c x) 2 μ := smoothTest_memLp_two hPC hPK
  have hPI : Integrable P μ := by
    have hI := hPL.integrable_mul hu
    change Integrable (fun x => (fderiv ℝ φ x v*c x)*u x) μ at hI
    simpa only [P,mul_assoc] using hI
  have hQI : Integrable (fun x => φ x*Q x) μ := hφL.integrable_mul hDCU
  have hAI : Integrable (fun x => φ x*(c x*a x)) μ := hφL.integrable_mul hCA
  have hF (x : X) : fderiv ℝ (φ*c) x v * u x = P x+φ x*Q x := by
    rw [fderiv_mul (hφ.differentiable (by simp) x) (hc.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,P,Q]
    ring
  have hA (x : X) : (φ*c) x * a x = φ x*(c x*a x) := by simp only [Pi.mul_apply,mul_assoc]
  have hTest := hWeak (φ*c) (hφ.mul hc) hK.mul_right
  simp_rw [hF,hA] at hTest
  rw [integral_add hPI hQI] at hTest
  change (∫ x, P x ∂μ) = -(∫ x, φ x*(c x*a x+Q x) ∂μ)
  simp_rw [mul_add]
  rw [integral_add hAI hQI]
  linarith only [hTest]

theorem actual_smooth_cutoff_control_local_kinetic
    (v : X) (u a : X → ℝ) (hu : Measurable u) (ha : Measurable a)
    (hu₂ : Integrable (fun x => u x^2) μ) (ha₂ : Integrable (fun x => a x^2) μ)
    (c : X → ℝ) (hc : ContDiff ℝ ∞ c) (hcb : ∀ x, |c x| ≤ 1)
    (S : Set X) (hS : MeasurableSet S) (D γ : ℝ) (hD : 0 ≤ D)
    (hSlope : ∀ x, |fderiv ℝ c x v| ≤ D)
    (hOff : ∀ x ∉ S, c x = γ ∧ fderiv ℝ c x v = 0)
    (hNear : ∀ x, |c x-γ| ≤ 1)
    (hWeak : IsWeakDirectionalDerivative (μ := μ) v u a) :
    ∃ b : X → ℝ, b = (fun x => c x*a x+fderiv ℝ c x v*u x) ∧ Measurable b ∧
      Integrable (fun x => b x^2) μ ∧
      IsWeakDirectionalDerivative (μ := μ) v (fun x => c x*u x) b ∧
      (∫ x, (b x-γ*a x)^2 ∂μ) ≤
        2*((∫ x in S, a x^2 ∂μ)+D^2*(∫ x in S, u x^2 ∂μ)) := by
  let Q (x : X) := fderiv ℝ c x v*u x
  let b (x : X) := c x*a x+Q x
  have hDC : Continuous (fun x => fderiv ℝ c x v) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hA : MemLp (fun x => c x*a x) 2 μ :=
    bounded_real_weight_memLp_two c a hc.continuous.measurable ha ha₂ 1 zero_le_one hcb
  have hQ : MemLp Q 2 μ := bounded_real_weight_memLp_two _ _ hDC.measurable hu hu₂ D hD hSlope
  have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
  have hAL := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  have hbL : MemLp b 2 μ := hA.add hQ
  have hbM : Measurable b :=
    (hc.continuous.measurable.mul ha).add (hDC.measurable.mul hu)
  have hWb := genuine_weak_smooth_multiplier v u a hU c hc hA hQ hWeak
  refine ⟨b,rfl,hbM,(memLp_two_iff_integrable_sq hbL.aestronglyMeasurable).mp hbL,hWb,?_⟩
  have hDiff : Integrable (fun x => (b x-γ*a x)^2) μ :=
    (memLp_two_iff_integrable_sq (hbL.sub (hAL.const_smul γ)).aestronglyMeasurable).mp
      (hbL.sub (hAL.const_smul γ))
  let G (x : X) := 2*(a x^2+D^2*u x^2)
  have hG : Integrable G μ := (ha₂.add (hu₂.const_mul _)).const_mul _
  have hPoint (x : X) : (b x-γ*a x)^2 ≤ S.indicator G x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hL : (c x-γ)^2 ≤ 1 := by
        simpa only [one_pow,sq_abs] using ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hNear x))
      have hR : (fderiv ℝ c x v)^2 ≤ D^2 := by
        simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hD).mpr (hSlope x))
      have hL' := mul_le_mul_of_nonneg_right hL (sq_nonneg (a x))
      have hR' := mul_le_mul_of_nonneg_right hR (sq_nonneg (u x))
      have hEq : b x-γ*a x = (c x-γ)*a x + fderiv ℝ c x v*u x := by
        unfold b Q
        ring
      rw [hEq]
      have hSum : (((c x-γ)*a x)+(fderiv ℝ c x v*u x))^2 ≤
          2*((((c x-γ)*a x)^2)+((fderiv ℝ c x v*u x)^2)) := by
        nlinarith only [sq_nonneg ((c x-γ)*a x-fderiv ℝ c x v*u x)]
      exact hSum.trans (by simpa only [G,mul_pow,one_mul] using
        mul_le_mul_of_nonneg_left (add_le_add hL' hR') (by norm_num : (0:ℝ) ≤ 2))
    · rw [indicator_of_notMem hx]
      simp only [b,Q,(hOff x hx).1,(hOff x hx).2,zero_mul,add_zero,sub_self,zero_pow (by decide : 2≠0),le_refl]
  calc
    _ ≤ ∫ x, S.indicator G x ∂μ := integral_mono hDiff (hG.indicator hS) hPoint
    _ = _ := by
      rw [integral_indicator hS]
      unfold G
      rw [integral_const_mul,integral_add ha₂.integrableOn (hu₂.const_mul _).integrableOn,
        integral_const_mul]

end FermionicRecovery
