import TFIMInteractionShift
import TFIMGibbsTestGraph
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

namespace SignedTFIM
open MeasureTheory
open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem integrable_radialGaussian (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (a : ℂ)) (by simpa using ha) 0 0).norm
  simpa [Complex.norm_exp, Complex.mul_re, pow_two] using h

/-- A genuine quadratic lower bound on the potential makes the unnormalized Gibbs
measure finite, with no assumed finite partition constant. -/
theorem finiteGibbs_of_quadratic (V : E → ℝ) (hV : Continuous V) (a C : ℝ) (ha : 0 < a)
    (hQuad : ∀ x, a * ‖x‖^2 - C ≤ V x) : IsFiniteMeasure (gibbsMeasure volume V) := by
  have hI : Integrable (gibbsWeight V) :=
    ((integrable_radialGaussian a ha).const_mul (Real.exp C)).mono
      (Real.continuous_exp.comp hV.neg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        change ‖Real.exp (-V x)‖ ≤ ‖Real.exp C * Real.exp (-a * ‖x‖^2)‖
        simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hQuad x]))
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- The quadratic Gaussian energy minus a finite affine spin partition has finite mass. -/
theorem finiteGibbs_affineSpinSum {S : Type*} [Fintype S] [Nonempty S]
    (Q : E → ℝ) (hQ : Continuous Q) (offset : S → ℝ) (spin : S → E)
    (q : ℝ) (hq : 0 < q) (hLower : ∀ x, q * ‖x‖^2 ≤ Q x) :
    IsFiniteMeasure (gibbsMeasure volume
      (fun x => Q x - Real.log (∑ j : S, Real.exp (offset j + ⟪spin j, x⟫_ℝ)))) := by
  classical
  let Z := fun x : E => ∑ j : S, Real.exp (offset j + ⟪spin j, x⟫_ℝ)
  let A := ∑ j : S, |offset j|
  let B := ∑ j : S, ‖spin j‖
  let C := Real.log (Fintype.card S : ℝ) + A + B^2/(2*q)
  have hZ (x : E) : 0 < Z x :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hlog (x : E) : Real.log (Z x) ≤ Real.log (Fintype.card S : ℝ) + A + B*‖x‖ := by
    have hu (j : S) : offset j + ⟪spin j, x⟫_ℝ ≤ A + B * ‖x‖ := by
      have hA : offset j ≤ A := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |offset j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
      have hB : ‖spin j‖ ≤ B :=
        Finset.single_le_sum (f := fun j => ‖spin j‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
      exact add_le_add hA ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    have hsum : Z x ≤ (Fintype.card S : ℝ) * Real.exp (A+B*‖x‖) := by
      unfold Z
      calc
        _ ≤ ∑ j : S, Real.exp (A+B*‖x‖) := Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr (hu j))
        _ = _ := by simp
    have hl := Real.log_le_log (hZ x) hsum
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    linarith
  have hC : Continuous (fun x => Q x - Real.log (Z x)) := by
    refine hQ.sub ((continuous_finset_sum _ fun i _ => Real.continuous_exp.comp
      (continuous_const.add (continuous_const.inner continuous_id))).log fun x => (hZ x).ne')
  refine finiteGibbs_of_quadratic _ hC (q/2) C (by positivity) (fun x => ?_)
  have hYoung : B * ‖x‖ ≤ (q/2)*‖x‖^2 + B^2/(2*q) := by
    have HH : (B*‖x‖ - q/2*‖x‖^2)*(2*q) ≤ B^2 := by
      nlinarith [sq_nonneg (q * ‖x‖ - B)]
    have hh := (le_div_iff₀ (by positivity : 0 < 2*q)).2 HH
    linarith
  dsimp only [C]
  linarith [hLower x, hlog x, hYoung]

noncomputable def finiteTFIMGaussianPotential {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) : ℝ :=
  quadratic (sameTimeOperator P) (fun j => x j)/2 -
    Real.log (∑ σ : (N × ZMod M) → Bool,
      Real.exp ((∑ j : N × ZMod M, (
        (trotterTimeCoupling (B j.1 * δ)) * spinValue (σ j) * spinValue (σ (j.1,j.2+1))
          + δ * h j.1 * spinValue (σ j))) +
        ⟪WithLp.toLp 2 (fun j : N × ZMod M => Real.sqrt δ * spinValue (σ j)), x⟫_ℝ))

theorem finiteTFIMGaussianPotential_finiteMass {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {M : ℕ} [NeZero M] (J : Matrix N N ℝ) (hJ : J.IsHermitian)
    (ε : ℝ) (hε : 0 < ε) (B h : N → ℝ) (δ : ℝ) :
    let A := J + (ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
    ∃ P : Matrix N N ℝ, P*A=1 ∧ A*P=1 ∧
      IsFiniteMeasure (gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)) := by
  classical
  obtain ⟨hW, _, P, hPA, hAP, hP⟩ := shiftedInteraction_positive_and_inv_lower J hJ ε hε
  refine ⟨P, hPA, hAP, ?_⟩
  unfold finiteTFIMGaussianPotential
  refine finiteGibbs_affineSpinSum _ ?_ _ _ ((interactionWidth J hJ + ε)⁻¹/2)
    (by positivity) (fun x => ?_)
  · unfold quadratic
    fun_prop
  · have hquad := sameTime_psd_shift_lower P (interactionWidth J hJ+ε)⁻¹ hP (fun j => x j)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith

noncomputable def gaussianSitePartition {N : Type*} {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (x : N × ZMod M → ℝ) (i : N) : ℝ :=
  ∑ σ : ZMod M → Bool, Real.exp (∑ k : ZMod M, (
    trotterTimeCoupling (B i * δ) * spinValue (σ k) * spinValue (σ (k+1)) +
      (δ*h i + Real.sqrt δ*x (i,k))*spinValue (σ k)))

theorem finiteTFIMGaussianPotential_siteForm {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) :
    finiteTFIMGaussianPotential P B h δ x =
      quadratic (sameTimeOperator P) (fun j => x j)/2 -
        ∑ i : N, Real.log (gaussianSitePartition B h δ (fun j => x j) i) := by
  classical
  let w := fun i : N => fun σ : ZMod M → Bool => Real.exp (∑ k : ZMod M, (
    trotterTimeCoupling (B i * δ) * spinValue (σ k) * spinValue (σ (k+1)) +
      (δ*h i + Real.sqrt δ*x (i,k))*spinValue (σ k)))
  have hZ (i : N) : 0 < gaussianSitePartition B h δ (fun j => x j) i :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold finiteTFIMGaussianPotential
  rw [← Real.log_prod Finset.univ (gaussianSitePartition B h δ (fun j => x j)) (fun i _ => (hZ i).ne')]
  congr 2
  change _ = ∏ i : N, ∑ σ : ZMod M → Bool, w i σ
  rw [Fintype.prod_sum w]
  let τ : ((N × ZMod M) → Bool) ≃ (N → ZMod M → Bool) :=
    ⟨fun σ i k => σ (i,k), fun σ j => σ j.1 j.2, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv τ _ _ (fun σ => ?_)
  simp only [w, ← Real.exp_sum, PiLp.inner_apply]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [τ]
  ring

#print axioms finiteTFIMGaussianPotential_siteForm
#print axioms finiteTFIMGaussianPotential_finiteMass
#print axioms finiteGibbs_affineSpinSum
#print axioms finiteGibbs_of_quadratic
end SignedTFIM
