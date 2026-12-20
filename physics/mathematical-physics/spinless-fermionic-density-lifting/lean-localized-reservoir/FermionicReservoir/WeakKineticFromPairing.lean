import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import FermionicReservoir.Providers.InnerProductDual
import FermionicReservoir.Providers.RealL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# A bounded compact-test kinetic pairing yields an actual L² weak derivative

The hypotheses are a measurable square-integrable state and an L²-norm bound
for its actual smooth compact directional test pairing. The conclusion is an
actual measurable weak derivative with the same bound in squared kinetic
energy. The proof factors the test functional through the image in L², uses
Hahn–Banach, and constructs its Riesz representative. There is no hypothesis
that test functions are dense or that the state already has weak derivatives.

For the lattice reservoir one must still prove the premise for its exact
merged Slater. This module itself gives no lattice or Garrigue coverage.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace FermionicReservoir

set_option maxHeartbeats 650000

private theorem bounded_linear_test_riesz {T H : Type*}
    [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : T →ₗ[ℝ] H) (L : T →ₗ[ℝ] ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hL : ∀ t, ‖L t‖ ≤ B * ‖J t‖) :
    ∃ w : H, ‖w‖ ≤ B ∧ ∀ t, ⟪w, J t⟫_ℝ = L t := by
  have hk : LinearMap.ker J ≤ LinearMap.ker L := by
    intro t ht
    have he : J t = 0 := LinearMap.mem_ker.mp ht
    apply LinearMap.mem_ker.mpr
    have h := hL t
    rw [he, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let p := LinearMap.range J
  let Q := (LinearMap.ker J).liftQ L hk
  let Lp : p →ₗ[ℝ] ℝ := Q.comp J.quotKerEquivRange.symm.toLinearMap
  have hfactor (t : T) (ht : J t ∈ p) : Lp ⟨J t, ht⟩ = L t := by
    change Q (J.quotKerEquivRange.symm ⟨J t, ht⟩) = L t
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hLp (w : p) : ‖Lp w‖ ≤ B * ‖w‖ := by
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp w.property
    have hw : w = ⟨J t, LinearMap.mem_range_self J t⟩ := Subtype.ext ht.symm
    rw [hw, hfactor]
    exact hL t
  let G := Lp.mkContinuous B hLp
  obtain ⟨Gext, hExt, hNorm⟩ := Real.exists_extension_norm_eq p G
  let w := (InnerProductSpace.toDual ℝ H).symm Gext
  have hwNorm : ‖w‖ = ‖Gext‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map _
  refine ⟨w, (hwNorm.trans hNorm).le.trans (Lp.mkContinuous_norm_le hB hLp), ?_⟩
  intro t
  change ⟪(InnerProductSpace.toDual ℝ H).symm Gext, J t⟫_ℝ = L t
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hExt ⟨J t, LinearMap.mem_range_self J t⟩).trans (hfactor t _)

section Compacts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

private def smoothCompactTestSubmodule (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (Y → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f ∧ HasCompactSupport f at hf
    change ContDiff ℝ ∞ g ∧ HasCompactSupport g at hg
    change ContDiff ℝ ∞ (f+g) ∧ HasCompactSupport (f+g)
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f ∧ HasCompactSupport f at hf
    change ContDiff ℝ ∞ (c • f) ∧ HasCompactSupport (c • f)
    exact ⟨hf.1.const_smul c, HasCompactSupport.smul_left hf.2⟩

private theorem square_integrable_of_continuous_compact {f : X → ℝ}
    (hf : Continuous f) (hK : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) μ :=
  (hf.pow 2).integrable_of_hasCompactSupport
    (by simpa only [pow_two] using hK.mul_right)

private theorem test_memLp_two (f : smoothCompactTestSubmodule X) :
    MemLp (f : X → ℝ) 2 μ :=
  (memLp_two_iff_integrable_sq f.property.1.continuous.aestronglyMeasurable).mpr
    (square_integrable_of_continuous_compact f.property.1.continuous f.property.2)

private theorem l2_norm_sq_integral {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [RCLike.inner_apply, pow_two, hx]

private theorem l2_norm_eq_sqrt_integral {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [← l2_norm_sq_integral hf, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private noncomputable def compactTestEmbedL2 :
    smoothCompactTestSubmodule X →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (test_memLp_two (μ := μ) f).toLp f
  map_add' f g := (test_memLp_two (μ := μ) f).toLp_add (test_memLp_two (μ := μ) g)
  map_smul' c f := (test_memLp_two (μ := μ) f).toLp_const_smul c

private theorem integrable_compact_directional_mul (u : X → ℝ) (hu : MemLp u 2 μ)
    (v : X) (f : smoothCompactTestSubmodule X) :
    Integrable (fun x => fderiv ℝ (f : X → ℝ) x v * u x) μ := by
  let d : X → ℝ := fun x => fderiv ℝ (f : X → ℝ) x v
  have hc : Continuous d :=
    (f.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdK : HasCompactSupport d := f.property.2.fderiv_apply ℝ v
  have hd : MemLp d 2 μ := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (square_integrable_of_continuous_compact hc hdK)
  -- Pointwise scalar Young bound (no need for an L² Hölder theorem).
  refine ((hd.integrable_sq.add hu.integrable_sq).div_const 2).mono'
    (hd.1.mul hu.1) ?_
  filter_upwards with x
  change ‖d x*u x‖ ≤ (d x^2+u x^2)/2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|d x| - |u x|), sq_abs (d x), sq_abs (u x)]

private noncomputable def compactTestDirectionalPairing
    (u : X → ℝ) (hu : MemLp u 2 μ) (v : X) :
    smoothCompactTestSubmodule X →ₗ[ℝ] ℝ where
  toFun f := -(∫ x, fderiv ℝ (f : X → ℝ) x v * u x ∂μ)
  map_add' f g := by
    have h (x : X) :
        fderiv ℝ ((f + g : smoothCompactTestSubmodule X) : X → ℝ) x v * u x =
          fderiv ℝ (f : X → ℝ) x v * u x + fderiv ℝ (g : X → ℝ) x v * u x := by
      change fderiv ℝ ((f : X → ℝ) + (g : X → ℝ)) x v * u x = _
      rw [fderiv_add (f.property.1.differentiable (by simp) x)
        (g.property.1.differentiable (by simp) x), ContinuousLinearMap.add_apply, add_mul]
    simp_rw [h]
    rw [integral_add (integrable_compact_directional_mul u hu v f)
      (integrable_compact_directional_mul u hu v g), neg_add]
  map_smul' c f := by
    have h (x : X) :
        fderiv ℝ ((c • f : smoothCompactTestSubmodule X) : X → ℝ) x v * u x =
          c * (fderiv ℝ (f : X → ℝ) x v * u x) := by
      change fderiv ℝ (c • (f : X → ℝ)) x v * u x = _
      rw [fderiv_const_smul (f.property.1.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_assoc]
    simp_rw [h]
    rw [integral_const_mul]
    simp only [RingHom.id_apply, smul_eq_mul, mul_neg]

/-- The exact Fréchet coordinate test definition; no continuity for u or its derivative. -/
def IsWeakDirectionalDerivative (v : X) (u a : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, fderiv ℝ φ x v * u x ∂μ) = -(∫ x, φ x * a x ∂μ)

/-- Produces an actual Borel measurable weak derivative and its kinetic bound. -/
theorem weakDirectionalDerivative_of_bounded_test_pairing
    (v : X) (u : X → ℝ) (hu : MemLp u 2 μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hTest : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      |∫ x, fderiv ℝ φ x v * u x ∂μ| ≤ B * Real.sqrt (∫ x, φ x ^ 2 ∂μ)) :
    ∃ a : X → ℝ, Measurable a ∧ Integrable (fun x => a x ^ 2) μ ∧
      IsWeakDirectionalDerivative (μ := μ) v u a ∧ (∫ x, a x ^ 2 ∂μ) ≤ B ^ 2 := by
  let J : smoothCompactTestSubmodule X →ₗ[ℝ] Lp ℝ 2 μ := compactTestEmbedL2 (X := X) (μ := μ)
  let L : smoothCompactTestSubmodule X →ₗ[ℝ] ℝ := compactTestDirectionalPairing (μ := μ) u hu v
  have hJE (f : smoothCompactTestSubmodule X) :
      J f = (test_memLp_two (μ := μ) f).toLp (f : X → ℝ) := rfl
  have hLE (f : smoothCompactTestSubmodule X) :
      L f = -(∫ x, fderiv ℝ (f : X → ℝ) x v * u x ∂μ) := rfl
  have hJN (f : smoothCompactTestSubmodule X) :
      ‖J f‖ = Real.sqrt (∫ x, ((f : X → ℝ) x)^2 ∂μ) := by
    rw [hJE f]
    exact l2_norm_eq_sqrt_integral (test_memLp_two (μ := μ) f)
  have hLN (f : smoothCompactTestSubmodule X) :
      ‖L f‖ = |∫ x, fderiv ℝ (f : X → ℝ) x v * u x ∂μ| := by
    rw [hLE f, norm_neg, Real.norm_eq_abs]
  have hL (f : smoothCompactTestSubmodule X) : ‖L f‖ ≤ B * ‖J f‖ := by
    rw [hLN f, hJN f]
    exact hTest f f.property.1 f.property.2
  obtain ⟨w, hw, hPair⟩ := bounded_linear_test_riesz J L B hB hL
  let hm : AEMeasurable (w : X → ℝ) μ := (Lp.aestronglyMeasurable w).aemeasurable
  let a := hm.mk (w : X → ℝ)
  have hae : (w : X → ℝ) =ᵐ[μ] a := hm.ae_eq_mk
  have ha : Measurable a := hm.measurable_mk
  have haSq : Integrable (fun x => a x ^ 2) μ :=
    (Lp.memLp w).integrable_sq.congr (hae.mono fun x hx => congrArg (fun t : ℝ => t ^ 2) hx)
  refine ⟨a, ha, haSq, ?_, ?_⟩
  · intro φ hC hK
    let f : smoothCompactTestSubmodule X := ⟨φ, hC, hK⟩
    have hPair' := hPair f
    have hPhi : (f : X → ℝ) = φ := rfl
    have hPairIntegral : ⟪w, J f⟫_ℝ = ∫ x, φ x * a x ∂μ := by
      rw [hJE f, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hae, (test_memLp_two (μ := μ) f).coeFn_toLp] with x hwx hfx
      have hφx : (f : X → ℝ) x = φ x := congrFun hPhi x
      rw [RCLike.inner_apply, hwx, hfx, hφx] <;> simp [mul_comm]
    rw [hPairIntegral, hLE f, hPhi] at hPair'
    linarith
  · have hSq : ‖w‖ ^ 2 = ∫ x, a x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      simp [RCLike.inner_apply, pow_two, hx]
    rw [← hSq]
    exact pow_le_pow_left₀ (norm_nonneg w) hw 2

end Compacts

end FermionicReservoir
