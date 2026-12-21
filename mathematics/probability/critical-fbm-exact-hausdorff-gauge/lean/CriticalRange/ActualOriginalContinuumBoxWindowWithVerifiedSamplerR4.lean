import CriticalRange.PittSpectralSignedCovariance
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CriticalRange.ActualFBMAnchoredGridCovariance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open Set MeasureTheory Function Matrix
open scoped BigOperators Matrix RealInnerProductSpace

namespace CriticalRange
namespace HLYFrequencyGram
noncomputable section

/-- Exact signed Pitt pair form restricted to one measurable band. The
normalizer is the same across bands, labels, and all field coordinates. -/
def bandGram {N : ℕ} {J : Type*} (H A : ℝ) (u : J → PittSpectralSpace N)
    (S : Set (PittSpectralSpace N)) : Matrix J J ℝ :=
  fun i j => (∫ ξ in S, pittSpectralPairKernel H (u i) (u j) ξ ∂volume)/A

private theorem pittCosKernel_neg {N : ℕ} (H : ℝ) (t ξ : PittSpectralSpace N) :
    pittSpectralCosKernel H (-t) ξ = pittSpectralCosKernel H t ξ := by
  unfold pittSpectralCosKernel pittSpectralCosIncrement pittSpectralAngle
  rw [inner_neg_left, mul_neg, Real.cos_neg]

theorem bandGram_isHermitian {N : ℕ} {J : Type*} (H A : ℝ)
    (u : J → PittSpectralSpace N) (S : Set (PittSpectralSpace N)) :
    (bandGram H A u S).IsHermitian := by
  change (bandGram H A u S)ᴴ = bandGram H A u S
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  change (∫ ξ in S, pittSpectralPairKernel H (u j) (u i) ξ ∂volume)/A =
    (∫ ξ in S, pittSpectralPairKernel H (u i) (u j) ξ ∂volume)/A
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by
    unfold pittSpectralPairKernel
    have hflip : u j - u i = -(u i - u j) := by abel
    rw [hflip, pittCosKernel_neg, add_comm (pittSpectralCosKernel H (u j) ξ)
      (pittSpectralCosKernel H (u i) ξ)])

/-- The Gram quadratic is still literally the nonnegative residual
energy when a spectral band is restricted, including singular bands. -/
theorem bandGram_quadratic {N : ℕ} (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) {J : Type} [Fintype J]
    (A : ℝ) (u : J → PittSpectralSpace N) (c : J → ℝ) (S : Set (PittSpectralSpace N)) :
    (∑ i, ∑ j, c i * c j * bandGram H A u S i j) =
      (∫ ξ in S, pittSpectralResidualEnergyIntegrand H u c ξ ∂volume)/A := by
  let μ : Measure (PittSpectralSpace N) := volume.restrict S
  let F : J → J → PittSpectralSpace N → ℝ :=
    fun i j ξ => c i * c j * pittSpectralPairKernel H (u i) (u j) ξ
  have hF (i j : J) : Integrable (F i j) μ :=
    ((pitt_spectral_pair_integrable hN hH hH₁ (u i) (u j)).const_mul (c i * c j)).integrableOn
  have hsum (i : J) : Integrable (fun ξ => ∑ j, F i j ξ) μ :=
    integrable_finset_sum (Finset.univ : Finset J) (fun j _ => hF i j)
  have hpoint :
      (∫ ξ, pittSpectralResidualEnergyIntegrand H u c ξ ∂μ) =
        ∫ ξ, ∑ i, ∑ j, F i j ξ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall
      (pitt_spectral_residual_weighted_polarization H u c))
  change _ = (∫ ξ, pittSpectralResidualEnergyIntegrand H u c ξ ∂μ)/A
  rw [hpoint, integral_finset_sum (Finset.univ : Finset J) (fun i _ => hsum i), Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum (Finset.univ : Finset J) (fun j _ => hF i j), Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change c i*c j*((∫ ξ, pittSpectralPairKernel H (u i) (u j) ξ ∂μ)/A) =
    (∫ ξ, (c i*c j)*pittSpectralPairKernel H (u i) (u j) ξ ∂μ)/A
  rw [integral_const_mul]
  ring

theorem bandGram_posSemidef {N : ℕ} (hN : 0 < N) {H A : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (hA : 0 < A) {J : Type} [Fintype J]
    (u : J → PittSpectralSpace N) (S : Set (PittSpectralSpace N)) :
    (bandGram H A u S).PosSemidef := by
  refine ⟨bandGram_isHermitian H A u S, ?_⟩
  intro c
  have hq : star c ⬝ᵥ (bandGram H A u S *ᵥ c) =
      ∑ i, ∑ j, c i * c j * bandGram H A u S i j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [hq, bandGram_quadratic hN hH hH₁ A u c S]
  apply div_nonneg _ hA.le
  apply integral_nonneg
  intro ξ
  exact mul_nonneg (sq_nonneg _)
    (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))

private theorem real_psd_factor {J : Type*} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℝ} (hQ : Q.PosSemidef) :
    ∃ C : Matrix J J ℝ, C*Cᵀ = Q := by
  let U : Matrix J J ℝ := hQ.isHermitian.eigenvectorUnitary
  let vals := hQ.isHermitian.eigenvalues
  let D : Matrix J J ℝ := Matrix.diagonal (fun i => Real.sqrt (vals i))
  have hSpec : Q = U * Matrix.diagonal vals * Uᵀ := by
    simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.spectral_theorem
  have hD : D*D = Matrix.diagonal vals := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  refine ⟨U*D,?_⟩
  rw [Matrix.transpose_mul, hDt]
  calc
    _ = U*(D*D)*Uᵀ := by simp only [Matrix.mul_assoc]
    _ = Q := by rw [hD, ← hSpec]

/-- Scalar-band covariance sums exactly, with arbitrary disjoint measurable
sets and the remainder included as one member of the finite partition. -/
theorem bandGram_sum {N : ℕ} (hN : 0 < N) {H A : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (hA : 0 < A)
    (hK : ∀ u : PittSpectralSpace N, pittSpectralEnergy H u = A*‖u‖^(2*H))
    {J B : Type*} [Fintype B]
    (u : J → PittSpectralSpace N) (S : B → Set (PittSpectralSpace N))
    (hS : ∀ b, MeasurableSet (S b)) (hDisj : Pairwise (Disjoint on S))
    (hCover : (⋃ b, S b) = Set.univ) (i j : J) :
    (∑ b, bandGram H A u (S b) i j) = isotropicFBMCovariance H (u i) (u j) := by
  change (∑ b, (∫ ξ in S b, pittSpectralPairKernel H (u i) (u j) ξ ∂volume)/A) = _
  have hi := pitt_spectral_pair_integrable hN hH hH₁ (u i) (u j)
  rw [← Finset.sum_div, ← integral_iUnion_fintype hS hDisj (fun _ => hi.integrableOn),
    hCover, Measure.restrict_univ, pitt_spectral_pair_integral_eq_covariance hN hH hH₁ hK]
  field_simp [hA.ne']

/-- Actual spectral bands produce real square-root factors of the
finite array (all labels and all independent coordinates together).
The sum covariance is the exact isotropic increment covariance,
even for repeated labels or a singular spectrum on an individual band. -/
theorem hly_band_factors_sum_to_literal_covariance {N : ℕ} (hN : 0 < N)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {J : Type} {B : Type*} [Fintype J] [DecidableEq J] [Fintype B]
      (d : ℕ) (u : J → PittSpectralSpace N) (S : B → Set (PittSpectralSpace N)),
      (∀ b, MeasurableSet (S b)) → Pairwise (Disjoint on S) →
      (⋃ b, S b) = Set.univ →
      ∃ L : B → Matrix (J × Fin d) (J × Fin d) ℝ,
        (∀ b, L b*(L b)ᵀ = Matrix.blockDiagonal
          (fun _ : Fin d => bandGram H A u (S b))) ∧
        ∀ (i j : J) (c c' : Fin d),
          (∑ b, (L b*(L b)ᵀ) (i,c) (j,c')) =
            if c=c' then isotropicFBMCovariance H (u i) (u j) else 0 := by
  obtain ⟨A,hA,hK⟩ := pitt_spectral_energy_normalizer hN hH hH₁
  refine ⟨A,hA,?_⟩
  intro J B instJ instD instB d u S hS hDisj hCover
  have hPSD (b : B) := bandGram_posSemidef hN hH hH₁ hA u (S b)
  let C (b : B) : Matrix J J ℝ := Classical.choose (real_psd_factor (hPSD b))
  have hC (b : B) : C b*(C b)ᵀ = bandGram H A u (S b) :=
    Classical.choose_spec (real_psd_factor (hPSD b))
  let L (b : B) : Matrix (J × Fin d) (J × Fin d) ℝ :=
    Matrix.blockDiagonal (fun _ : Fin d => C b)
  have hL (b : B) : L b*(L b)ᵀ = Matrix.blockDiagonal
    (fun _ : Fin d => bandGram H A u (S b)) := by
    dsimp only [L]
    rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
    simp only [hC]
  refine ⟨L,hL,?_⟩
  intro i j c c'
  by_cases hc : c=c'
  · subst c'
    simpa only [hL, Matrix.blockDiagonal_apply_eq, if_pos rfl] using
      bandGram_sum hN hH hH₁ hA hK u S hS hDisj hCover i j
  · simp only [hL, Matrix.blockDiagonal_apply_ne _ _ _ hc, if_neg hc, Finset.sum_const_zero]

end
end HLYFrequencyGram
end CriticalRange



open Set MeasureTheory ProbabilityTheory Function Matrix
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

private def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
private def decay (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)/2)

private theorem phase_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem decay_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    decay (∑ i ∈ s, f i) = ∏ i ∈ s, decay (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [decay]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    unfold decay
    rw [Complex.ofReal_add]
    have h : -((f i : ℂ) + ((∑ j ∈ s, f j : ℝ) : ℂ))/2 =
        -(f i : ℂ)/2 + -((∑ j ∈ s, f j : ℝ) : ℂ)/2 := by ring
    rw [h,Complex.exp_add]

private theorem measurable_phase : Measurable phase := by
  unfold phase
  fun_prop

private theorem linear_weights {I : Type*} [Fintype I] (L : (I → ℝ) →L[ℝ] ℝ) :
    ∃ a : I → ℝ, ∀ y, L y = ∑ i, a i*y i := by
  classical
  let T (i : I) := L.comp (ContinuousLinearMap.single ℝ (fun _ : I => ℝ) i)
  refine ⟨fun i => T i 1, fun y => ?_⟩
  calc
    L y = ∑ i, T i (y i) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I => ℝ) L y).symm
    _ = _ := Finset.sum_congr rfl (fun i _ => by
      calc
        T i (y i) = T i (y i • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
        _ = y i*T i 1 := by rw [map_smul,smul_eq_mul]
        _ = _ := mul_comm _ _)

private theorem centeredClmCharacter {I : Type*} [Fintype I]
    (μ : Measure (I → ℝ)) [IsGaussian μ]
    (hm : ∀ j, (∫ y : I → ℝ, y j ∂μ) = 0)
    (L : (I → ℝ) →L[ℝ] ℝ) :
    (∫ y, phase (L y) ∂μ) = decay (Var[L;μ]) := by
  obtain ⟨a,ha⟩ := linear_weights L
  have hfun : (L : (I → ℝ) → ℝ) = (fun y => ∑ j, a j*y j) := funext ha
  have hcent : (∫ y, L y ∂μ) = 0 := by
    rw [hfun, integral_finset_sum]
    · simp only [integral_const_mul,hm,mul_zero,Finset.sum_const_zero]
    · exact fun j _ =>
        (IsGaussian.integrable_dual μ (ContinuousLinearMap.proj j)).const_mul (a j)
  change charFunDual μ L = _
  rw [IsGaussian.charFunDual_eq (μ:=μ) L]
  simp only [decay, integral_complex_ofReal,hcent,Complex.ofReal_zero,
    zero_mul,zero_sub,neg_div]

/-- Uses the actual coordinate-product laws of the original field, not
an assumption about the Fourier character of the anchored array. -/
private theorem original_coordinate_character {Ω V I : Type} [MeasurableSpace Ω]
    [MeasurableSpace V] [NormedAddCommGroup V] [Fintype I] {d : ℕ}
    (P : Measure Ω) (x : Ω × V → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H) (t : I → V)
    (L : Fin d → (I → ℝ) →L[ℝ] ℝ) :
    (∫ ω, phase (∑ i, L i (literalFBMFiniteEval x t ω i)) ∂P) =
      ∏ i, decay (Var[(fun ω => L i (literalFBMFiniteEval x t ω i));P]) := by
  let ξ := literalFBMScalarFiniteLaw P x t
  let E := literalFBMFiniteEval x t
  let φ (i : Fin d) : (I → ℝ) → ℂ := fun y => phase (L i y)
  haveI (i : Fin d) : IsGaussian (ξ i) := law.gaussian t i
  have hE : Measurable E := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) i).measurable.comp
        (hx.comp (measurable_id.prodMk measurable_const))))
  have hφ (i : Fin d) : Measurable (φ i) :=
    measurable_phase.comp (L i).continuous.measurable
  have hf : Measurable (fun y : Fin d → I → ℝ => ∏ i, φ i (y i)) :=
    Finset.measurable_prod _ (fun i _ => (hφ i).comp (measurable_pi_apply i))
  calc
    _ = (∫ ω, ∏ i, φ i (E ω i) ∂P) := by simp only [phase_sum,φ,E]
    _ = (∫ y : Fin d → I → ℝ, ∏ i, φ i (y i) ∂(P.map E)) :=
      (integral_map hE.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∏ i, ∫ y, φ i y ∂(ξ i) := by
      change (∫ y, ∏ i, φ i (y i) ∂(P.map (literalFBMFiniteEval x t))) = _
      rw [law.coordinateProduct t,integral_fintype_prod_eq_prod]
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (∫ y, φ i y ∂(ξ i)) = decay (Var[L i;ξ i]) from
        centeredClmCharacter (ξ i) (law.centered t i) (L i)]
      have hEi : Measurable (fun ω => E ω i) := (measurable_pi_apply i).comp hE
      exact congrArg decay (variance_map (μ:=P) (L i).continuous.measurable.aemeasurable
        hEi.aemeasurable)

section Original

variable {Ω : Type} [MeasurableSpace Ω] {N d : ℕ} {J : Type} [Fintype J]

def hlyOriginalAnchoredGrid (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d))
    (b : PittSpectralSpace N) (u : J → PittSpectralSpace N) (ω : Ω) :
    J × Fin d → ℝ :=
  fun p => literalAnchoredFBMCoordinate x b (u p.1) p.2 ω

omit [Fintype J] in
private theorem actualGrid_measurable
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (b : PittSpectralSpace N) (u : J → PittSpectralSpace N) : Measurable (hlyOriginalAnchoredGrid x b u) := by
  apply measurable_pi_lambda
  intro p
  have hf (t : PittSpectralSpace N) : Measurable (fun ω : Ω => x (ω,t) p.2) :=
    (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) p.2).measurable.comp
      (hx.comp (measurable_id.prodMk measurable_const))
  exact (hf (b + u p.1)).sub (hf b)

private theorem anchored_zero_covariance (H : ℝ) (hH : 0 < H)
    (u v : PittSpectralSpace N) :
    isotropicAnchoredCrossCovariance H 0 u v = isotropicFBMCovariance H u v := by
  have h : v + -u = -(u-v) := by abel
  have h2 : 2*H ≠ 0 := by positivity
  simp only [isotropicAnchoredCrossCovariance,isotropicFBMCovariance,
    zero_add,norm_neg,norm_zero,Real.zero_rpow h2,sub_zero,h]
  ring

set_option maxHeartbeats 500000 in
private theorem original_grid_character
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (H : ℝ) (hH : 0 < H) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (b : PittSpectralSpace N) (u : J → PittSpectralSpace N) (a : J × Fin d → ℝ) :
    (∫ ω, phase (∑ p, a p*hlyOriginalAnchoredGrid x b u ω p) ∂P) =
      decay (∑ c : Fin d, ∑ i : J, ∑ j : J, a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j)) := by
  let t : Option J → PittSpectralSpace N := fun j => j.elim b (fun k => b+u k)
  let F (c : Fin d) (j : J) := fun ω => a (j,c)*hlyOriginalAnchoredGrid x b u ω (j,c)
  let L (c : Fin d) : (Option J → ℝ) →L[ℝ] ℝ :=
    ∑ j, a (j,c) • ((ContinuousLinearMap.proj (some j) : (Option J → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj none : (Option J → ℝ) →L[ℝ] ℝ))
  have hApp (c : Fin d) (ω : Ω) : L c (literalFBMFiniteEval x t ω c) = ∑ j, F c j ω := by
    simp only [L,F,t,hlyOriginalAnchoredGrid,literalAnchoredFBMCoordinate,Pi.sub_apply,
      literalFBMCoordinate,literalFBMFiniteEval,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,Option.elim_some,
      Option.elim_none]
  have hL₂ (c : Fin d) (j : J) : MemLp (F c j) 2 P :=
    (literal_fbm_anchored_coordinate_memLp P x hx H law b (u j) c).const_mul (a (j,c))
  have hVar (c : Fin d) :
      Var[(fun ω => L c (literalFBMFiniteEval x t ω c));P] =
        ∑ i : J, ∑ j : J, a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j) := by
    simp only [hApp]
    have hm : AEMeasurable (fun ω => ∑ j, F c j ω) P :=
      (memLp_finset_sum (Finset.univ : Finset J) (fun j _ => hL₂ c j)).aemeasurable
    rw [← covariance_self hm,covariance_fun_sum_fun_sum (hL₂ c) (hL₂ c)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp only [F,hlyOriginalAnchoredGrid]
    rw [covariance_mul_left,covariance_mul_right,
      literal_fbm_anchored_coordinate_covariance P x hx H law,
      if_pos rfl,sub_self,anchored_zero_covariance H hH]
    ring
  have hChar := original_coordinate_character P x hx H law t L
  calc
    _ = (∫ ω, phase (∑ c, L c (literalFBMFiniteEval x t ω c)) ∂P) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
      apply congrArg phase
      calc
        _ = ∑ i : J, ∑ c : Fin d, F c i ω :=
          Fintype.sum_prod_type (fun p : J × Fin d => a p*hlyOriginalAnchoredGrid x b u ω p)
        _ = ∑ c : Fin d, ∑ i : J, F c i ω := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun c _ => (hApp c ω).symm)
    _ = ∏ c : Fin d, decay (Var[(fun ω => L c (literalFBMFiniteEval x t ω c));P]) := hChar
    _ = ∏ c : Fin d,
        decay (∑ i : J, ∑ j : J, a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j)) :=
      Finset.prod_congr rfl (fun c _ => congrArg decay (hVar c))
    _ = _ := (decay_sum Finset.univ _).symm

end Original


section GaussianRows

variable {I B : Type*} [Fintype I] [Fintype B]

/-- The iid scalar coordinates within one standard-normal row. -/
def normalRow (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ : I => gaussianReal 0 1)

instance normalRow_probability : IsProbabilityMeasure (normalRow I) := by
  unfold normalRow
  infer_instance

/-- A single auxiliary product of whole rows for the union of the
finite scales, with one disjoint spectral block per row. -/
def normalRows (B I : Type*) [Fintype B] [Fintype I] :
    Measure (B → I → ℝ) :=
  Measure.pi (fun _ : B => normalRow I)

instance normalRows_probability : IsProbabilityMeasure (normalRows B I) := by
  unfold normalRows
  infer_instance

def matrixGaussianRow (C : Matrix I I ℝ) (g : I → ℝ) (i : I) : ℝ :=
  ∑ j, C i j*g j

theorem matrixGaussianRow_measurable (C : Matrix I I ℝ) : Measurable (matrixGaussianRow C) := by
  apply measurable_pi_lambda
  intro i
  unfold matrixGaussianRow
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))

def spectralBandSample (L : B → Matrix I I ℝ) (b : B) (g : B → I → ℝ) : I → ℝ :=
  matrixGaussianRow (L b) (g b)

def spectralTotalSample (L : B → Matrix I I ℝ) (g : B → I → ℝ) (i : I) : ℝ :=
  ∑ b, spectralBandSample L b g i

theorem spectralTotalSample_measurable (L : B → Matrix I I ℝ) :
    Measurable (spectralTotalSample L) := by
  apply measurable_pi_lambda
  intro i
  unfold spectralTotalSample
  refine Finset.measurable_sum _ (fun b _ => ?_)
  exact (measurable_pi_apply i).comp
    ((matrixGaussianRow_measurable (L b)).comp (measurable_pi_apply b))

theorem spectralBandSample_independent (L : B → Matrix I I ℝ) :
    iIndepFun (spectralBandSample L) (normalRows B I) := by
  unfold spectralBandSample normalRows
  exact iIndepFun_pi (fun b => (matrixGaussianRow_measurable (L b)).aemeasurable)

private theorem standard_normal_character (a : ℝ) :
    (∫ z, phase (a*z) ∂(gaussianReal 0 1)) = decay (a^2) := by
  calc
    _ = charFun (gaussianReal 0 1) a := by
      rw [charFun_apply_real]
      simp only [phase,Complex.ofReal_mul]
    _ = _ := by
      rw [charFun_gaussianReal]
      simp only [decay,Complex.ofReal_pow,Complex.ofReal_zero,NNReal.coe_one,Complex.ofReal_one,
        mul_zero,zero_mul,one_mul,zero_sub,neg_div]

private theorem normalRow_character (a : I → ℝ) :
    (∫ g, phase (∑ j, a j*g j) ∂(normalRow I)) = decay (∑ j, (a j)^2) := by
  calc
    _ = (∫ g, ∏ j, phase (a j*g j) ∂(normalRow I)) := by simp only [phase_sum]
    _ = ∏ j, (∫ y, phase (a j*y) ∂(gaussianReal 0 1)) := by
      exact integral_fintype_prod_eq_prod (fun j y => phase (a j*y))
    _ = _ := by rw [decay_sum]; simp only [standard_normal_character]

private theorem matrixGaussianRow_contract (C : Matrix I I ℝ) (a z : I → ℝ) :
    (∑ i, a i*matrixGaussianRow C z i) = ∑ j, (∑ i, a i*C i j)*z j := by
  calc
    _ = ∑ i, ∑ j, (a i*C i j)*z j := by
      simp only [matrixGaussianRow,Finset.mul_sum,mul_assoc]
    _ = ∑ j, ∑ i, (a i*C i j)*z j := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

private theorem quadratic_covariance (C : Matrix I I ℝ) (a : I → ℝ) :
    (∑ j, (∑ i, a i*C i j)^2) =
      ∑ i, ∑ k, a i*a k*(C*Cᵀ) i k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, (a i*C i j)*(a k*C k j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pow_two,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ =>
        Finset.mul_sum (Finset.univ : Finset I) (fun k => a k*C k j) (a i*C i j))
    _ = ∑ i, ∑ j, ∑ k, (a i*C i j)*(a k*C k j) := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, (a i*C i j)*(a k*C k j) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun k _ => Finset.sum_congr rfl (fun j _ => by ring)))

private theorem spectralTotal_character (L : B → Matrix I I ℝ) (a : I → ℝ) :
    (∫ g, phase (∑ i, a i*spectralTotalSample L g i) ∂(normalRows B I)) =
      decay (∑ i, ∑ k, a i*a k*(∑ b, (L b*(L b)ᵀ) i k)) := by
  let W (b : B) (z : I → ℝ) := ∑ j, (∑ i, a i*L b i j)*z j
  have hweight (g : B → I → ℝ) :
      (∑ i, a i*spectralTotalSample L g i) = ∑ b, W b (g b) := by
    simp only [spectralTotalSample,Finset.mul_sum,spectralBandSample]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => matrixGaussianRow_contract (L b) a (g b))
  have hsum :
      (∑ b, ∑ i, ∑ k, a i*a k*(L b*(L b)ᵀ) i k) =
      ∑ i, ∑ k, a i*a k*(∑ b, (L b*(L b)ᵀ) i k) := by
    calc
      _ = ∑ i, ∑ b, ∑ k, a i*a k*(L b*(L b)ᵀ) i k := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ b, a i*a k*(L b*(L b)ᵀ) i k :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := by simp only [Finset.mul_sum]
  calc
    _ = (∫ g, ∏ b, phase (W b (g b)) ∂(normalRows B I)) := by simp only [hweight,phase_sum]
    _ = ∏ b, ∫ g, phase (W b g) ∂(normalRow I) :=
      integral_fintype_prod_eq_prod (fun b g => phase (W b g))
    _ = _ := by
      simp only [W,normalRow_character,quadratic_covariance,← decay_sum, hsum]

end GaussianRows

section Combined

variable {Ω : Type} [MeasurableSpace Ω] {N d : ℕ}
variable {J : Type} [Fintype J] [DecidableEq J]
variable {B : Type*} [Fintype B]

/-- On an arbitrary fixed union of finite quadrature labels, the exact
restricted Pitt band factors acting on independent standard-normal rows
give a single sum with precisely the original anchored fBM law. No
hypothesis about this joint characteristic function or independence of
original increments is supplied. -/
theorem hly_actual_independent_band_sum_common_law_uniform (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
        {J B : Type} [Fintype J] [DecidableEq J] [Fintype B]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
        (law : IsLiteralIsotropicFBMFiniteLaw P x H) (b : PittSpectralSpace N)
        (u : J → PittSpectralSpace N) (S : B → Set (PittSpectralSpace N))
        (_ : ∀ j, MeasurableSet (S j)) (_ : Pairwise (Disjoint on S))
        (_ : (⋃ j, S j) = Set.univ),
        ∃ L : B → Matrix (J × Fin d) (J × Fin d) ℝ,
          (∀ j, L j*(L j)ᵀ = Matrix.blockDiagonal
            (fun _ : Fin d => HLYFrequencyGram.bandGram H A u (S j))) ∧
          iIndepFun (spectralBandSample L) (normalRows B (J × Fin d)) ∧
          (normalRows B (J × Fin d)).map (spectralTotalSample L) =
            P.map (hlyOriginalAnchoredGrid x b u) := by
  obtain ⟨A,hA,hG⟩ := HLYFrequencyGram.hly_band_factors_sum_to_literal_covariance hN hH hH₁
  refine ⟨A,hA,?_⟩
  intro Ω instΩ d J B instJ instDecJ instB P instP x hx law b u S hS hD hU
  obtain ⟨L,hL,hcov⟩ := hG d u S hS hD hU
  refine ⟨L,hL,spectralBandSample_independent L,?_⟩
  have ht := spectralTotalSample_measurable L
  have ha := actualGrid_measurable x hx b u
  haveI : IsProbabilityMeasure ((normalRows B (J × Fin d)).map (spectralTotalSample L)) :=
    Measure.isProbabilityMeasure_map ht.aemeasurable
  haveI : IsProbabilityMeasure (P.map (hlyOriginalAnchoredGrid x b u)) :=
    Measure.isProbabilityMeasure_map ha.aemeasurable
  apply Measure.ext_of_charFunDual
  funext T
  obtain ⟨a,hr⟩ := linear_weights T
  have hφ : Measurable (fun y : J × Fin d → ℝ => phase (T y)) :=
    measurable_phase.comp T.continuous.measurable
  have hcollapse :
      (∑ p : J × Fin d, ∑ q : J × Fin d,
        a p*a q*(∑ j, (L j*(L j)ᵀ) p q)) =
      ∑ c : Fin d, ∑ i : J, ∑ j : J,
        a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j) := by
    calc
      _ = ∑ i : J, ∑ c : Fin d, ∑ j : J, ∑ c' : Fin d,
          a (i,c)*a (j,c')*(if c=c' then isotropicFBMCovariance H (u i) (u j) else 0) := by
        simp only [Fintype.sum_prod_type,hcov]
      _ = ∑ i : J, ∑ j : J, ∑ c : Fin d, ∑ c' : Fin d,
          a (i,c)*a (j,c')*(if c=c' then isotropicFBMCovariance H (u i) (u j) else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i : J, ∑ j : J, ∑ c : Fin d,
          a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun c _ => ?_)))
        rw [Finset.sum_eq_single c]
        · rw [if_pos rfl]
        · intro c' hc' hne
          rw [if_neg (Ne.symm hne),mul_zero]
        · exact fun hn => (hn (Finset.mem_univ c)).elim
      _ = ∑ i : J, ∑ c : Fin d, ∑ j : J,
          a (i,c)*a (j,c)*isotropicFBMCovariance H (u i) (u j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change (∫ y, phase (T y) ∂((normalRows B (J × Fin d)).map (spectralTotalSample L))) =
    ∫ y, phase (T y) ∂(P.map (hlyOriginalAnchoredGrid x b u))
  rw [integral_map ht.aemeasurable hφ.aestronglyMeasurable,
    integral_map ha.aemeasurable hφ.aestronglyMeasurable]
  simp only [hr,spectralTotal_character,original_grid_character P x hx H hH law b u,hcollapse]

end Combined
end
end HLYFrequencyLaw
end CriticalRange



/-! The high and low frequency scale loss is measured on the actual
signed Pitt integral. Exact Haar dilation is sufficient, so no new
radial integration or smooth spectral cutoff is required. -/

open Set MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace CriticalRange
namespace HLYFrequencyTail
noncomputable section

def lowSet (N : ℕ) (r : ℝ) : Set (PittSpectralSpace N) :=
  {ξ | ‖ξ‖ ≤ r}

def highSet (N : ℕ) (r : ℝ) : Set (PittSpectralSpace N) :=
  {ξ | r ≤ ‖ξ‖}

def bandSet (N : ℕ) (a b : ℝ) : Set (PittSpectralSpace N) :=
  {ξ | a ≤ ‖ξ‖ ∧ ‖ξ‖ < b}

def lowEnvelope {N : ℕ} (H r : ℝ) : PittSpectralSpace N → ℝ :=
  (lowSet N r).indicator (fun ξ => ‖ξ‖^2*pittSpectralWeight N H ‖ξ‖)

def highEnvelope {N : ℕ} (H r : ℝ) : PittSpectralSpace N → ℝ :=
  (highSet N r).indicator (fun ξ => pittSpectralWeight N H ‖ξ‖)

theorem lowSet_measurable (N : ℕ) (r : ℝ) : MeasurableSet (lowSet N r) :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem highSet_measurable (N : ℕ) (r : ℝ) : MeasurableSet (highSet N r) :=
  measurableSet_le measurable_const continuous_norm.measurable

theorem bandSet_measurable (N : ℕ) (a b : ℝ) : MeasurableSet (bandSet N a b) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem low_nonneg {N : ℕ} (H r : ℝ) (ξ : PittSpectralSpace N) :
    0 ≤ lowEnvelope H r ξ := by
  unfold lowEnvelope
  by_cases h : ξ ∈ lowSet N r
  · rw [indicator_of_mem h]
    exact mul_nonneg (sq_nonneg _) (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))
  · rw [indicator_of_notMem h]

private theorem high_nonneg {N : ℕ} (H r : ℝ) (ξ : PittSpectralSpace N) :
    0 ≤ highEnvelope H r ξ := by
  unfold highEnvelope
  by_cases h : ξ ∈ highSet N r
  · rw [indicator_of_mem h]
    exact pitt_spectral_weight_nonneg N H (norm_nonneg ξ)
  · rw [indicator_of_notMem h]

private theorem low_integrable_one {N : ℕ} (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) :
    Integrable (lowEnvelope (N:=N) H 1) volume := by
  have hEq : lowEnvelope (N:=N) H 1 =
      (lowSet N 1).indicator (fun ξ => pittSpectralEnvelope N H ‖ξ‖) := by
    funext ξ
    unfold lowEnvelope
    by_cases h : ξ ∈ lowSet N 1
    · have hsq : ‖ξ‖^(2:ℕ) ≤ (1:ℝ) := by
        have h' : ‖ξ‖ ≤ 1 := h
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg ξ) h' 2
      rw [indicator_of_mem h,indicator_of_mem h,pittSpectralEnvelope,min_eq_left hsq]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  rw [hEq]
  exact (pitt_spectral_envelope_integrable hN hH hH₁).indicator (lowSet_measurable N 1)

private theorem high_integrable_one {N : ℕ} (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) :
    Integrable (highEnvelope (N:=N) H 1) volume := by
  have hEq : highEnvelope (N:=N) H 1 =
      (highSet N 1).indicator (fun ξ => pittSpectralEnvelope N H ‖ξ‖) := by
    funext ξ
    unfold highEnvelope
    by_cases h : ξ ∈ highSet N 1
    · have hsq : (1:ℝ) ≤ ‖ξ‖^(2:ℕ) := one_le_pow₀ h
      rw [indicator_of_mem h,indicator_of_mem h,pittSpectralEnvelope,min_eq_right hsq,one_mul]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  rw [hEq]
  exact (pitt_spectral_envelope_integrable hN hH hH₁).indicator (highSet_measurable N 1)

private theorem weight_scale {N : ℕ} (H r : ℝ) (hr : 0 < r) (ξ : PittSpectralSpace N) :
    pittSpectralWeight N H ‖r • ξ‖ =
      r^(-(N:ℝ)-2*H)*pittSpectralWeight N H ‖ξ‖ := by
  unfold pittSpectralWeight
  rw [norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg ξ)]

private theorem low_scale {N : ℕ} (H r : ℝ) (hr : 0 < r) (ξ : PittSpectralSpace N) :
    lowEnvelope H r (r • ξ) = r^(2-(N:ℝ)-2*H)*lowEnvelope H 1 ξ := by
  have hm : r • ξ ∈ lowSet N r ↔ ξ ∈ lowSet N 1 := by
    change ‖r • ξ‖ ≤ r ↔ ‖ξ‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    calc
      _ ↔ r*‖ξ‖ ≤ r*1 := by rw [mul_one]
      _ ↔ _ := mul_le_mul_iff_right₀ hr
  unfold lowEnvelope
  by_cases h : ξ ∈ lowSet N 1
  · rw [indicator_of_mem (hm.mpr h),indicator_of_mem h,weight_scale H r hr,
      norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    have hm' : r^(2:ℕ)*r^(-(N:ℝ)-2*H)=r^(2-(N:ℝ)-2*H) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hr]
      congr 1 <;> norm_num <;> ring
    rw [← hm']
    ring
  · rw [indicator_of_notMem (fun he => h (hm.mp he)),indicator_of_notMem h,mul_zero]

private theorem high_scale {N : ℕ} (H r : ℝ) (hr : 0 < r) (ξ : PittSpectralSpace N) :
    highEnvelope H r (r • ξ) = r^(-(N:ℝ)-2*H)*highEnvelope H 1 ξ := by
  have hm : r • ξ ∈ highSet N r ↔ ξ ∈ highSet N 1 := by
    change r ≤ ‖r • ξ‖ ↔ 1 ≤ ‖ξ‖
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    calc
      _ ↔ r*1 ≤ r*‖ξ‖ := by rw [mul_one]
      _ ↔ _ := mul_le_mul_iff_right₀ hr
  unfold highEnvelope
  by_cases h : ξ ∈ highSet N 1
  · rw [indicator_of_mem (hm.mpr h),indicator_of_mem h,weight_scale H r hr]
  · rw [indicator_of_notMem (fun he => h (hm.mp he)),indicator_of_notMem h,mul_zero]

private theorem dilation_integral {N : ℕ} {r : ℝ} (hr : 0 < r) (p : ℝ)
    (f g : PittSpectralSpace N → ℝ) (h : ∀ x, f (r • x) = r^p*g x) :
    (∫ x, f x ∂volume) = r^((N:ℝ)+p)*∫ x, g x ∂volume := by
  have hHaar : (∫ x, f (r • x) ∂volume) = (r^N)⁻¹ * (∫ x, f x ∂volume) := by
    simpa only [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] using
      (Measure.integral_comp_smul_of_nonneg (volume : Measure (PittSpectralSpace N)) f r
        (hR := hr.le))
  have hInt : (r^N)⁻¹*(∫ x, f x ∂volume) = r^p*(∫ x, g x ∂volume) := by
    rw [← hHaar]
    simp_rw [h]
    rw [integral_const_mul]
  calc
    _ = (r^N)*((r^N)⁻¹*(∫ x, f x ∂volume)) := by
      rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
    _ = _ := by rw [hInt, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]

theorem low_integrable {N : ℕ} (hN : 0 < N) {H r : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (hr : 0 < r) :
    Integrable (lowEnvelope (N:=N) H r) volume := by
  have h := (low_integrable_one hN hH hH₁).const_mul (r^(2-(N:ℝ)-2*H))
  exact (MeasureTheory.integrable_comp_smul_iff volume (lowEnvelope H r) hr.ne').mp
    (by simpa only [low_scale H r hr] using h)

theorem high_integrable {N : ℕ} (hN : 0 < N) {H r : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (hr : 0 < r) :
    Integrable (highEnvelope (N:=N) H r) volume := by
  have h := (high_integrable_one hN hH hH₁).const_mul (r^(-(N:ℝ)-2*H))
  exact (MeasureTheory.integrable_comp_smul_iff volume (highEnvelope H r) hr.ne').mp
    (by simpa only [high_scale H r hr] using h)

theorem low_integral_scale (N : ℕ) (H r : ℝ) (hr : 0 < r) :
    (∫ ξ : PittSpectralSpace N, lowEnvelope H r ξ ∂volume) =
      r^(2-2*H)*(∫ ξ : PittSpectralSpace N, lowEnvelope H 1 ξ ∂volume) := by
  have f := dilation_integral hr (2-(N:ℝ)-2*H) (lowEnvelope (N:=N) H r)
    (lowEnvelope H 1) (low_scale H r hr)
  have hh : (N:ℝ)+(2-(N:ℝ)-2*H)=2-2*H := by ring
  rw [hh] at f
  exact f

theorem high_integral_scale (N : ℕ) (H r : ℝ) (hr : 0 < r) :
    (∫ ξ : PittSpectralSpace N, highEnvelope H r ξ ∂volume) =
      r^(-2*H)*(∫ ξ : PittSpectralSpace N, highEnvelope H 1 ξ ∂volume) := by
  have f := dilation_integral hr (-(N:ℝ)-2*H) (highEnvelope (N:=N) H r)
    (highEnvelope H 1) (high_scale H r hr)
  have hh : (N:ℝ)+(-(N:ℝ)-2*H) = -2*H := by ring
  rw [hh] at f
  exact f


private theorem increment_le_sq (x : ℝ) :
    2*(1-Real.cos x) ≤ x^(2:ℕ) := by
  have hs : Real.sin (x/2)^(2:ℕ) ≤ (x/2)^(2:ℕ) := by
    have t := pow_le_pow_left₀ (abs_nonneg (Real.sin (x/2)))
      (Real.abs_sin_le_abs (x := x/2)) 2
    simpa only [sq_abs] using t
  have hc : Real.cos x = Real.cos (x/2)^2 - Real.sin (x/2)^2 := by
    calc
      Real.cos x = Real.cos (2*(x/2)) := by rw [show (2:ℝ)*(x/2)=x by ring]
      _ = _ := Real.cos_two_mul' (x/2)
  rw [hc]
  nlinarith only [hs,Real.sin_sq_add_cos_sq (x/2)]

private theorem kernel_le_low {N : ℕ} (H : ℝ) (u ξ : PittSpectralSpace N) :
    pittSpectralCosKernel H u ξ ≤
      ((2*Real.pi)*‖u‖)^2*(‖ξ‖^2*pittSpectralWeight N H ‖ξ‖) := by
  have hp : 0 ≤ (2*Real.pi:ℝ) := mul_nonneg (by norm_num) Real.pi_pos.le
  have hang : pittSpectralAngle u ξ^(2:ℕ) ≤ ((2*Real.pi)*‖u‖)^2*‖ξ‖^2 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u ξ) hp) (2:ℕ)
    simpa only [pittSpectralAngle,mul_pow,sq_abs,mul_assoc] using hh
  calc
    _ ≤ (((2*Real.pi)*‖u‖)^2*‖ξ‖^2)*pittSpectralWeight N H ‖ξ‖ := by
      exact mul_le_mul_of_nonneg_right ((increment_le_sq _).trans hang)
        (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))
    _ = _ := mul_assoc _ _ _

private theorem kernel_le_high {N : ℕ} (H : ℝ) (u ξ : PittSpectralSpace N) :
    pittSpectralCosKernel H u ξ ≤ 4*pittSpectralWeight N H ‖ξ‖ := by
  unfold pittSpectralCosKernel pittSpectralCosIncrement
  apply mul_le_mul_of_nonneg_right _ (pitt_spectral_weight_nonneg N H (norm_nonneg ξ))
  linarith only [Real.neg_one_le_cos (pittSpectralAngle u ξ)]

/-- True signed diagonal bandwidth omission bound, uniform in any
finite or infinite family of offsets u. Constants are the two actual
unit-integrals of the already integrable Pitt envelope. -/
theorem pitt_out_of_band_diagonal_bound {N : ℕ} (hN : 0 < N) {H a b : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (ha : 0 < a) (hb : 0 < b) (u : PittSpectralSpace N) :
    (∫ ξ in (bandSet N a b)ᶜ, pittSpectralPairKernel H u u ξ ∂volume) ≤
      ((2*Real.pi)*‖u‖)^2*a^(2-2*H)*(∫ ξ : PittSpectralSpace N, lowEnvelope H 1 ξ ∂volume)
        + 4*b^(-2*H)*(∫ ξ : PittSpectralSpace N, highEnvelope H 1 ξ ∂volume) := by
  have hdiag : pittSpectralPairKernel H u u = pittSpectralCosKernel H u := by
    funext ξ
    unfold pittSpectralPairKernel
    have hzero : pittSpectralCosKernel H (0:PittSpectralSpace N) ξ = 0 := by
      simp [pittSpectralCosKernel,pittSpectralCosIncrement,pittSpectralAngle]
    rw [sub_self,hzero]
    ring
  let K := ((2*Real.pi)*‖u‖)^2
  let μ : Measure (PittSpectralSpace N) := volume
  rw [hdiag,← integral_indicator (bandSet_measurable N a b).compl]
  have h1 : Integrable (((bandSet N a b)ᶜ).indicator (pittSpectralCosKernel H u)) μ :=
    (pitt_spectral_cosKernel_integrable hN hH hH₁ u).indicator (bandSet_measurable N a b).compl
  have h2 : Integrable (fun ξ : PittSpectralSpace N => K*lowEnvelope H a ξ + 4*highEnvelope H b ξ) μ :=
    ((low_integrable hN hH hH₁ ha).const_mul K).add
      ((high_integrable hN hH hH₁ hb).const_mul 4)
  calc
    _ ≤ (∫ ξ : PittSpectralSpace N, K*lowEnvelope H a ξ + 4*highEnvelope H b ξ ∂μ) := by
      apply integral_mono h1 h2
      intro ξ
      have l := mul_nonneg (sq_nonneg ((2*Real.pi)*‖u‖)) (low_nonneg H a ξ)
      have h := mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (high_nonneg H b ξ)
      by_cases hh : ξ ∈ (bandSet N a b)ᶜ
      · rw [indicator_of_mem hh]
        by_cases hb' : b ≤ ‖ξ‖
        · have hh' : ξ ∈ highSet N b := hb'
          apply le_trans (kernel_le_high H u ξ)
          have hf : highEnvelope H b ξ = pittSpectralWeight N H ‖ξ‖ :=
            indicator_of_mem hh' _
          rw [← hf]
          exact le_add_of_nonneg_left l
        · have ha' : ξ ∈ lowSet N a := by
            have he : ¬ (a ≤ ‖ξ‖ ∧ ‖ξ‖ < b) := hh
            exact le_of_lt (lt_of_not_ge (fun he' => he ⟨he',lt_of_not_ge hb'⟩))
          apply le_trans (kernel_le_low H u ξ)
          have hf : lowEnvelope H a ξ = ‖ξ‖^2*pittSpectralWeight N H ‖ξ‖ :=
            indicator_of_mem ha' _
          rw [← hf]
          exact le_add_of_nonneg_right h
      · rw [indicator_of_notMem hh]
        exact add_nonneg l h
    _ = _ := by
      rw [integral_add ((low_integrable hN hH hH₁ ha).const_mul K)
        ((high_integrable hN hH hH₁ hb).const_mul 4), integral_const_mul, integral_const_mul]
      simp only [low_integral_scale N H a ha,high_integral_scale N H b hb,K]
      ring

end
end HLYFrequencyTail
end CriticalRange



open Set MeasureTheory ProbabilityTheory Function Matrix
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

section RealGaussian

variable {I B : Type*} [Fintype I] [Fintype B]

def spectralDiagonal (L : B → Matrix I I ℝ) (i : I) : ℝ :=
  ∑ b, (L b*(L b)ᵀ) i i

theorem spectralDiagonal_nonneg (L : B → Matrix I I ℝ) (i : I) :
    0 ≤ spectralDiagonal L i := by
  unfold spectralDiagonal
  apply Finset.sum_nonneg
  intro b _
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (L b i j))

/-- The exact law of one observation of the sum of the given Gaussian
rows, with the diagonal from the actual rectangular factors. -/
theorem spectralTotal_scalar_gaussian (L : B → Matrix I I ℝ) (i : I) :
    (normalRows B I).map (fun g => spectralTotalSample L g i) =
      gaussianReal 0 ⟨spectralDiagonal L i,spectralDiagonal_nonneg L i⟩ := by
  classical
  let Z := fun g => spectralTotalSample L g i
  have hZ : Measurable Z := (measurable_pi_apply i).comp (spectralTotalSample_measurable L)
  haveI : IsProbabilityMeasure ((normalRows B I).map Z) :=
    Measure.isProbabilityMeasure_map hZ.aemeasurable
  change (normalRows B I).map Z = _
  apply Measure.ext_of_charFun
  funext t
  let a (j : I) := if j=i then t else 0
  have hweight (g : B → I → ℝ) :
      (∑ j, a j*spectralTotalSample L g j) = t*Z g := by
    rw [Finset.sum_eq_single i]
    · simp only [a,if_pos rfl,Z]
    · intro j _ h
      simp only [a,if_neg h,zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hquad :
      (∑ j, ∑ k, a j*a k*(∑ b, (L b*(L b)ᵀ) j k)) = t^2*spectralDiagonal L i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [a,if_pos rfl,pow_two,spectralDiagonal]
      · intro k _ h
        simp only [a,if_neg h,mul_zero,zero_mul]
      · exact fun h => (h (Finset.mem_univ i)).elim
    · intro j _ h
      simp only [a,if_neg h,zero_mul,Finset.sum_const_zero]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hf : Measurable (fun z : ℝ => phase (t*z)) :=
    measurable_phase.comp (measurable_const.mul measurable_id)
  calc
    _ = (∫ z, phase (t*z) ∂((normalRows B I).map Z)) := by
      rw [charFun_apply_real]
      simp only [phase,Complex.ofReal_mul]
    _ = (∫ g, phase (t*Z g) ∂(normalRows B I)) :=
      integral_map hZ.aemeasurable hf.aestronglyMeasurable
    _ = decay (t^2*spectralDiagonal L i) := by
      rw [← hquad, ← spectralTotal_character L a]
      simp only [hweight]
    _ = _ := by
      rw [charFun_gaussianReal]
      simp only [decay,NNReal.coe_mk,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero,
        mul_zero,zero_mul,zero_sub]
      congr 1
      ring

variable [DecidableEq B]

def omitCoefficients (L : B → Matrix I I ℝ) (b : B) (k : B) : Matrix I I ℝ :=
  if k=b then 0 else L k

theorem spectralTotal_omitCoefficients (L : B → Matrix I I ℝ) (b : B)
    (g : B → I → ℝ) (i : I) :
    spectralTotalSample (omitCoefficients L b) g i =
      spectralTotalSample L g i - spectralBandSample L b g i := by
  let w : B → ℝ := fun k => spectralBandSample L k g i
  have hterm (k : B) : spectralBandSample (omitCoefficients L b) k g i =
      w k - (if k=b then w k else 0) := by
    by_cases h : k=b
    · simp only [omitCoefficients,if_pos h,spectralBandSample,matrixGaussianRow,
        Matrix.zero_apply,zero_mul,Finset.sum_const_zero,sub_self]
    · simp only [w,omitCoefficients,if_neg h,spectralBandSample,sub_zero]
  have hsingle : (∑ k, if k=b then w k else 0)=w b := by
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl]
    · intro k _ h; rw [if_neg h]
    · exact fun h => (h (Finset.mem_univ b)).elim
  change (∑ k, spectralBandSample (omitCoefficients L b) k g i) = (∑ k, w k) - w b
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,hsingle]

end RealGaussian

section OriginalRemainder

variable {Ω : Type} [MeasurableSpace Ω] {N d : ℕ}
variable {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]

private theorem finite_remainder_partition (S : B → Set (PittSpectralSpace N))
    (hD : Pairwise (Disjoint on S)) (hU : (⋃ k, S k)=Set.univ) (b : B) :
    (⋃ k, if k=b then ∅ else S k) = (S b)ᶜ := by
  ext ξ
  simp only [Set.mem_iUnion,Set.mem_compl_iff]
  constructor
  · rintro ⟨k,hk⟩ hb
    by_cases h : k=b
    · simp only [if_pos h,Set.mem_empty_iff_false] at hk
    · rw [if_neg h] at hk
      exact Set.disjoint_left.mp (hD h) hk hb
  · intro hn
    have ho : ξ ∈ (⋃ k, S k) := by rw [hU]; exact Set.mem_univ ξ
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ho
    have hne : k ≠ b := fun e => hn (e ▸ hk)
    exact ⟨k,by simpa only [if_neg hne] using hk⟩

private theorem spectralDiagonal_omit_to_integral (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) (A : ℝ) (u : J → PittSpectralSpace N)
    (S : B → Set (PittSpectralSpace N)) (hS : ∀ k, MeasurableSet (S k))
    (hD : Pairwise (Disjoint on S)) (hU : (⋃ k, S k)=Set.univ)
    (L : B → Matrix (J × Fin d) (J × Fin d) ℝ)
    (hL : ∀ k, L k*(L k)ᵀ = Matrix.blockDiagonal
      (fun _ : Fin d => HLYFrequencyGram.bandGram H A u (S k)))
    (b : B) (i : J) (c : Fin d) :
    spectralDiagonal (omitCoefficients L b) (i,c) =
      (∫ ξ in (S b)ᶜ, pittSpectralPairKernel H (u i) (u i) ξ ∂volume)/A := by
  let T (k : B) : Set (PittSpectralSpace N) := if k=b then ∅ else S k
  have ht (k : B) : MeasurableSet (T k) := by
    by_cases h : k=b
    · simp [T,h]
    · simpa only [T,if_neg h] using hS k
  have hd : Pairwise (Disjoint on T) := by
    intro k l hne
    change Disjoint (T k) (T l)
    by_cases hk : k=b
    · simp [T,hk]
    by_cases hl : l=b
    · simp [T,hl]
    have hkl : Disjoint (S k) (S l) := hD hne
    simpa only [T,if_neg hk,if_neg hl] using hkl
  have hu : (⋃ k, T k) = (S b)ᶜ := finite_remainder_partition S hD hU b
  have hi := pitt_spectral_pair_integrable hN hH hH₁ (u i) (u i)
  have hpoint (k : B) :
      ((omitCoefficients L b k)*(omitCoefficients L b k)ᵀ) (i,c) (i,c) =
      (∫ ξ in T k, pittSpectralPairKernel H (u i) (u i) ξ ∂volume)/A := by
    by_cases h : k=b
    · simp [T,omitCoefficients,h]
    · rw [omitCoefficients,if_neg h,hL,Matrix.blockDiagonal_apply_eq]
      simp only [T,if_neg h,HLYFrequencyGram.bandGram]
  unfold spectralDiagonal
  simp only [hpoint]
  rw [← Finset.sum_div,← integral_iUnion_fintype ht hd (fun _ => hi.integrableOn),hu]

/-- For the very same finite common law, each coordinate of the error
obtained by keeping one band has an exact centered Gaussian law. Its
variance obeys the uniform whole-space Pitt cutoff bound, not a
pointwise approximation or an assumed independence of overlapping
errors. -/
theorem hly_original_shared_band_remainder_gaussian_uniform (hN : 0 < N) {H : ℝ}
    (hH : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
        {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
        (law : IsLiteralIsotropicFBMFiniteLaw P x H) (t : PittSpectralSpace N)
        (u : J → PittSpectralSpace N) (S : B → Set (PittSpectralSpace N))
        (_ : ∀ k, MeasurableSet (S k)) (_ : Pairwise (Disjoint on S))
        (_ : (⋃ k, S k) = Set.univ),
        ∃ L : B → Matrix (J × Fin d) (J × Fin d) ℝ,
          (∀ k, L k*(L k)ᵀ = Matrix.blockDiagonal
            (fun _ : Fin d => HLYFrequencyGram.bandGram H A u (S k))) ∧
          iIndepFun (spectralBandSample L) (normalRows B (J × Fin d)) ∧
          (normalRows B (J × Fin d)).map (spectralTotalSample L) =
            P.map (hlyOriginalAnchoredGrid x t u) ∧
          ∀ (b : B) (i : J) (c : Fin d),
            ∃ v : NNReal,
              (normalRows B (J × Fin d)).map
                (fun z => spectralTotalSample L z (i,c) - spectralBandSample L b z (i,c)) =
                gaussianReal 0 v ∧
              (v:ℝ) =
                (∫ ξ in (S b)ᶜ, pittSpectralPairKernel H (u i) (u i) ξ ∂volume)/A ∧
              ∀ {a lowHigh : ℝ}, 0 < a → 0 < lowHigh →
                S b = HLYFrequencyTail.bandSet N a lowHigh →
                (v:ℝ) ≤
                  (((2*Real.pi)*‖u i‖)^2*a^(2-2*H)*
                    (∫ ξ : PittSpectralSpace N, HLYFrequencyTail.lowEnvelope H 1 ξ ∂volume)
                    + 4*lowHigh^(-2*H)*
                    (∫ ξ : PittSpectralSpace N, HLYFrequencyTail.highEnvelope H 1 ξ ∂volume))/A := by
  obtain ⟨A,hA,hC⟩ := hly_actual_independent_band_sum_common_law_uniform hN hH hH₁
  refine ⟨A,hA,?_⟩
  intro Ω instΩ d J B instJ instDecJ instB instDecB P instP x hx law t u S hS hD hU
  obtain ⟨L,hL,hInd,hLaw⟩ := hC P x hx law t u S hS hD hU
  refine ⟨L,hL,hInd,hLaw,?_⟩
  intro b i c
  let M := omitCoefficients L b
  let v : NNReal := ⟨spectralDiagonal M (i,c),spectralDiagonal_nonneg M (i,c)⟩
  have hv : (v:ℝ) = (∫ ξ in (S b)ᶜ, pittSpectralPairKernel H (u i) (u i) ξ ∂volume)/A :=
    spectralDiagonal_omit_to_integral hN hH hH₁ A u S hS hD hU L hL b i c
  refine ⟨v,?_,hv,?_⟩
  · simpa only [M,v,spectralTotal_omitCoefficients] using spectralTotal_scalar_gaussian M (i,c)
  · intro a lowHigh ha hb hband
    rw [hv,hband]
    exact div_le_div_of_nonneg_right
      (HLYFrequencyTail.pitt_out_of_band_diagonal_bound hN hH hH₁ ha hb (u i)) hA.le

end OriginalRemainder
end
end HLYFrequencyLaw
end CriticalRange



open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

/-- The finite q-th absolute moment of one standard real normal. -/
def standardAbsoluteMoment (q : ℕ) : ℝ :=
  ∫ x : ℝ, ‖x‖^q ∂(gaussianReal 0 1)

private theorem gaussian_integrable_normPow (q : ℕ) (v : NNReal) :
    Integrable (fun x : ℝ => ‖x‖^q) (gaussianReal 0 v) := by
  have h : MemLp id (q : ENNReal) (gaussianReal (0:ℝ) v) := by
    exact memLp_id_gaussianReal' (q : ENNReal) (by simp)
  exact h.integrable_norm_pow'

/-- Standardization remains exact even at zero variance. -/
theorem gaussianReal_centered_normPow (q : ℕ) (v : NNReal) :
    (∫ x : ℝ, ‖x‖^q ∂(gaussianReal 0 v)) =
      (Real.sqrt (v:ℝ))^q*standardAbsoluteMoment q := by
  let s := Real.sqrt (v:ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s^2 = (v:ℝ) := Real.sq_sqrt v.2
  have hv : ((gaussianReal 0 1).map (s * ·)) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext hsq
  have hm : Measurable (fun x : ℝ => ‖x‖^q) := continuous_norm.measurable.pow_const q
  have hsm : Measurable (fun x : ℝ => s*x) := measurable_const.mul measurable_id
  have hpush :
      (∫ x : ℝ, ‖x‖^q ∂((gaussianReal 0 1).map (fun x : ℝ => s*x))) =
      ∫ x : ℝ, ‖s*x‖^q ∂(gaussianReal 0 1) :=
    integral_map hsm.aemeasurable hm.aestronglyMeasurable
  rw [← hv,hpush]
  simp only [norm_mul,Real.norm_of_nonneg hs,mul_pow,integral_const_mul,s,standardAbsoluteMoment]

theorem gaussianReal_centered_scalar_tail (q : ℕ) (v : NNReal) (r : ℝ) (hr : 0 ≤ r) :
    r^q*(gaussianReal 0 v).real {x : ℝ | r ≤ ‖x‖} ≤
      (Real.sqrt (v:ℝ))^q*standardAbsoluteMoment q := by
  rw [← gaussianReal_centered_normPow]
  have hh : {x : ℝ | r ≤ ‖x‖} ⊆ {x : ℝ | r^q ≤ ‖x‖^q} := by
    intro y hy
    exact pow_le_pow_left₀ hr hy q
  calc
    _ ≤ r^q*(gaussianReal 0 v).real {x : ℝ | r^q ≤ ‖x‖^q} :=
      mul_le_mul_of_nonneg_left (measureReal_mono hh) (pow_nonneg hr _)
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun x => pow_nonneg (norm_nonneg x) _))
      (gaussian_integrable_normPow q v) (r^q)

/-- On any sample space, the same moment bound applies when the actual
scalar random variable is the verified Gaussian pushforward. -/
theorem centered_scalar_fbm_error_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℝ) (hZ : Measurable Z) (v : NNReal)
    (hLaw : μ.map Z = gaussianReal 0 v) (q : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    r^q*μ.real {ω | r ≤ ‖Z ω‖} ≤ (Real.sqrt (v:ℝ))^q*standardAbsoluteMoment q := by
  have hM : MeasurableSet {x : ℝ | r ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have he : (μ.map Z).real {x : ℝ | r ≤ ‖x‖} = μ.real {ω | r ≤ ‖Z ω‖} := by
    simp only [measureReal_def,Measure.map_apply hZ hM] <;> rfl
  rw [← he,hLaw]
  exact gaussianReal_centered_scalar_tail q v r hr

end
end HLYFrequencyLaw
end CriticalRange


open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

section Weighted

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- A finite quadrature's total weight discarded because its actual
scalar Gaussian error exceeds the cutoff. No dependence on its number
of nodes is used. -/
def gaussianDiscardedWeight (w : J → ℝ) (Z : J → Ω → ℝ) (r : ℝ) (ω : Ω) : ℝ :=
  ∑ j, w j*({ω' | r ≤ ‖Z j ω'‖} : Set Ω).indicator (fun _ => (1 : ℝ)) ω

theorem gaussianDiscardedWeight_measurable (w : J → ℝ) (Z : J → Ω → ℝ)
    (hZ : ∀ j, Measurable (Z j)) (r : ℝ) :
    Measurable (gaussianDiscardedWeight w Z r) := by
  unfold gaussianDiscardedWeight
  refine Finset.measurable_sum _ (fun j _ => measurable_const.mul ?_)
  exact measurable_const.indicator (measurableSet_le measurable_const (hZ j).norm)

theorem gaussianDiscardedWeight_markov (P : Measure Ω) [IsFiniteMeasure P]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (Z : J → Ω → ℝ)
    (hZ : ∀ j, Measurable (Z j)) (v : J → NNReal)
    (hLaw : ∀ j, P.map (Z j) = gaussianReal 0 (v j))
    (q : ℕ) {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    τ * P.real {ω | τ ≤ gaussianDiscardedWeight w Z r ω} ≤
      ∑ j, w j*(((Real.sqrt (v j:ℝ))^q*standardAbsoluteMoment q)/(r^q)) := by
  let D (j : J) : Set Ω := {ω | r ≤ ‖Z j ω‖}
  have hD (j : J) : MeasurableSet (D j) :=
    measurableSet_le measurable_const (hZ j).norm
  let f (j : J) (ω : Ω) : ℝ := w j*(D j).indicator (fun _ => (1 : ℝ)) ω
  have hi (j : J) : Integrable (f j) P :=
    ((integrable_const (1:ℝ)).indicator (hD j)).const_mul (w j)
  have hW : Integrable (gaussianDiscardedWeight w Z r) P :=
    integrable_finset_sum Finset.univ (fun j _ => hi j)
  have hNonneg (ω : Ω) : 0 ≤ gaussianDiscardedWeight w Z r ω := by
    unfold gaussianDiscardedWeight
    refine Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  calc
    _ ≤ (∫ ω, gaussianDiscardedWeight w Z r ω ∂P) :=
      mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hNonneg) hW τ
    _ = ∑ j, w j*P.real (D j) := by
      change (∫ ω, ∑ j, f j ω ∂P) = _
      rw [integral_finset_sum Finset.univ (fun j _ => hi j)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [f,integral_const_mul,integral_indicator_const (1 : ℝ) (hD j),
        smul_eq_mul,mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
      apply (le_div_iff₀ (pow_pos hr _)).mpr
      rw [mul_comm]
      exact centered_scalar_fbm_error_tail P (Z j) (hZ j) (v j) (hLaw j) q r hr.le

end Weighted

end
end HLYFrequencyLaw
end CriticalRange



open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

section Aperture

variable {J C : Type*} [Fintype J] [Fintype C]

def gridApertureWeight (w : J → ℝ) (r : ℝ) (y : J × C → ℝ) : ℝ :=
  ∑ j, w j*({j' | ∀ c : C, ‖y (j',c)‖ ≤ r} : Set J).indicator (fun _ => (1 : ℝ)) j

private theorem aperture_component_measurable (j : J) (r : ℝ) :
    MeasurableSet {y : J × C → ℝ | ∀ c : C, ‖y (j,c)‖ ≤ r} := by
  have hE :
      {y : J × C → ℝ | ∀ c : C, ‖y (j,c)‖ ≤ r} =
      ⋂ c : C, {y : J × C → ℝ | ‖y (j,c)‖ ≤ r} := by
    ext y
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
  rw [hE]
  exact MeasurableSet.iInter (fun c =>
    measurableSet_le (measurable_pi_apply (j,c)).norm measurable_const)

theorem gridApertureWeight_measurable (w : J → ℝ) (r : ℝ) :
    Measurable (gridApertureWeight (C:=C) w r) := by
  unfold gridApertureWeight
  refine Finset.measurable_sum _ (fun j _ => measurable_const.mul ?_)
  have h : (fun y : J × C → ℝ =>
      ({j' | ∀ c : C, ‖y (j',c)‖ ≤ r} : Set J).indicator (fun _ => (1 : ℝ)) j) =
      ({y : J × C → ℝ | ∀ c : C, ‖y (j,c)‖ ≤ r} : Set (J × C → ℝ)).indicator
        (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : ∀ c : C, ‖y (j,c)‖ ≤ r
    · rw [indicator_of_mem (show j ∈ ({j' | ∀ c : C, ‖y (j',c)‖ ≤ r} : Set J) from hy),
        indicator_of_mem (show y ∈ ({y : J × C → ℝ | ∀ c : C, ‖y (j,c)‖ ≤ r} : Set _) from hy)]
    · rw [indicator_of_notMem (show j ∉ ({j' | ∀ c : C, ‖y (j',c)‖ ≤ r} : Set J) from hy),
        indicator_of_notMem (show y ∉ ({y : J × C → ℝ | ∀ c : C, ‖y (j,c)‖ ≤ r} : Set _) from hy)]
  rw [h]
  exact measurable_const.indicator (aperture_component_measurable j r)

def gridErrorWeight (w : J → ℝ) (e : ℝ) (y z : J × C → ℝ) : ℝ :=
  ∑ p : J × C, w p.1*({q | e ≤ ‖y q-z q‖} : Set (J × C)).indicator (fun _ => (1 : ℝ)) p

theorem gridErrorWeight_eq_discard {Ω : Type*} [MeasurableSpace Ω]
    (w : J → ℝ) (e : ℝ) (Y Z : Ω → J × C → ℝ) (ω : Ω) :
    gridErrorWeight w e (Y ω) (Z ω) =
      gaussianDiscardedWeight (fun p : J × C => w p.1) (fun p ω' => Y ω' p-Z ω' p) e ω := by
  unfold gridErrorWeight gaussianDiscardedWeight
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : e ≤ ‖Y ω p-Z ω p‖
  · rw [indicator_of_mem (show p ∈ ({q | e ≤ ‖Y ω q-Z ω q‖} : Set (J × C)) from h),
      indicator_of_mem (show ω ∈ ({ω' | e ≤ ‖Y ω' p-Z ω' p‖} : Set Ω) from h)]
  · rw [indicator_of_notMem (show p ∉ ({q | e ≤ ‖Y ω q-Z ω q‖} : Set (J × C)) from h),
      indicator_of_notMem (show ω ∉ ({ω' | e ≤ ‖Y ω' p-Z ω' p‖} : Set Ω) from h)]

/-- Finite, weighted aperture transfer: only positions with some
too-large coordinate error need to be discarded, not the whole sample
if a supremum fails. Each bad position can be charged to one coordinate. -/
theorem gridAperture_le_remainder (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (r e : ℝ)
    (y z : J × C → ℝ) :
    gridApertureWeight w r y ≤ gridApertureWeight w (r+e) z + gridErrorWeight w e y z := by
  classical
  let U : Set J := {j | ∀ c, ‖y (j,c)‖ ≤ r}
  let V : Set J := {j | ∀ c, ‖z (j,c)‖ ≤ r+e}
  let W : Set (J × C) := {p | e ≤ ‖y p-z p‖}
  let f (j : J) : ℝ := w j*U.indicator (fun _ => (1 : ℝ)) j
  let g (j : J) : ℝ := w j*V.indicator (fun _ => (1 : ℝ)) j
  let b (j : J) : ℝ := ∑ c : C, w j*W.indicator (fun _ => (1 : ℝ)) (j,c)
  change (∑ j, f j) ≤ (∑ j, g j) + ∑ p : J × C, w p.1*W.indicator (fun _ => (1 : ℝ)) p
  rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hbp (c : C) : 0 ≤ w j*W.indicator (fun _ => (1 : ℝ)) (j,c) :=
    mul_nonneg (hw j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hbn : 0 ≤ b j := Finset.sum_nonneg (fun c _ => hbp c)
  have hgn : 0 ≤ g j :=
    mul_nonneg (hw j) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  change f j ≤ g j+b j
  by_cases hu : j ∈ U
  · have hf : f j = w j := by simp only [f,indicator_of_mem hu,mul_one]
    rw [hf]
    by_cases hv : j ∈ V
    · have hg : g j = w j := by simp only [g,indicator_of_mem hv,mul_one]
      rw [hg]
      exact le_add_of_nonneg_right hbn
    · have hbad : ∃ c : C, (j,c) ∈ W := by
        by_contra h
        simp only [not_exists] at h
        apply hv
        intro c
        have ha : ‖y (j,c)‖ ≤ r := hu c
        have he : ‖y (j,c)-z (j,c)‖ < e := lt_of_not_ge (h c)
        calc
          _ = ‖y (j,c)-(y (j,c)-z (j,c))‖ := by
            rw [show y (j,c)-(y (j,c)-z (j,c))=z (j,c) by ring]
          _ ≤ ‖y (j,c)‖+‖y (j,c)-z (j,c)‖ := norm_sub_le _ _
          _ ≤ r+e := add_le_add ha he.le
      obtain ⟨c,hc⟩ := hbad
      have hcw : w j*W.indicator (fun _ => (1 : ℝ)) (j,c) ≤ b j :=
        Finset.single_le_sum (fun c' _ => hbp c') (Finset.mem_univ c)
      rw [indicator_of_mem hc,mul_one] at hcw
      exact hcw.trans (le_add_of_nonneg_left hgn)
  · simp only [f,indicator_of_notMem hu,mul_zero]
    exact add_nonneg hgn hbn

theorem gridErrorWeight_swap (w : J → ℝ) (e : ℝ) (y z : J × C → ℝ) :
    gridErrorWeight w e y z = gridErrorWeight w e z y := by
  have h : {p | e ≤ ‖y p-z p‖} = ({p | e ≤ ‖z p-y p‖} : Set (J × C)) := by
    ext p
    simp only [Set.mem_setOf_eq,norm_sub_rev]
  unfold gridErrorWeight
  simp_rw [h]

end Aperture
end
end HLYFrequencyLaw
end CriticalRange




open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

section FiniteWindow

variable {Ω J C B : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype C] [Fintype B]

/-- Three radii and an exact finite-window failure bound. Spectral-band
successes are independent, but original observations and omitted-band
errors need not be. A single discarded-weight allowance per scale is
enough in both directions. -/
theorem gridAperture_independent_window_failure
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → J × C → ℝ) (Z : B → Ω → J × C → ℝ)
    (hZ : ∀ k, Measurable (Z k)) (hInd : iIndepFun Z P)
    (w : B → J → ℝ) (hw : ∀ k j, 0 ≤ w k j)
    (r τ p ε : B → ℝ)
    (hRaw : ∀ k, p k ≤ P.real {ω | 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω)})
    (hErr : ∀ k, P.real {ω | τ k ≤ gridErrorWeight (w k) (r k) (Y ω) (Z k ω)} ≤ ε k) :
    P.real {ω | ∀ k, gridApertureWeight (w k) (3*r k) (Y ω) < τ k} ≤
      (∏ k, (1-p k+ε k)) + ∑ k, ε k := by
  classical
  let Good (k : B) : Set (J × C → ℝ) :=
    {z | 2*τ k ≤ gridApertureWeight (w k) (2*r k) z}
  let Raw (k : B) : Set Ω := {ω | 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω)}
  let Bad (k : B) : Set Ω := (Z k) ⁻¹' (Good k)ᶜ
  let Err (k : B) : Set Ω := {ω | τ k ≤ gridErrorWeight (w k) (r k) (Y ω) (Z k ω)}
  let Fail : Set Ω := {ω | ∀ k, gridApertureWeight (w k) (3*r k) (Y ω) < τ k}
  have hGood (k : B) : MeasurableSet (Good k) :=
    measurableSet_le measurable_const (gridApertureWeight_measurable (w k) (2*r k))
  have hGoodOn (k : B) : MeasurableSet ((Z k) ⁻¹' Good k) := (hZ k) (hGood k)
  have hLower (k : B) : Raw k ⊆ ((Z k) ⁻¹' Good k) ∪ Err k := by
    intro ω h
    by_cases he : ω ∈ Err k
    · exact Or.inr he
    · apply Or.inl
      change 2*τ k ≤ gridApertureWeight (w k) (2*r k) (Z k ω)
      have ht : 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω) := h
      have hε : gridErrorWeight (w k) (r k) (Y ω) (Z k ω) < τ k := lt_of_not_ge he
      have hComp := gridAperture_le_remainder (w k) (hw k) (r k) (r k) (Y ω) (Z k ω)
      rw [show r k+r k = 2*r k by ring] at hComp
      linarith only [ht,hε,hComp]
  have hBad (k : B) : P.real (Bad k) ≤ 1-p k+ε k := by
    change P.real (((Z k) ⁻¹' Good k)ᶜ) ≤ _
    rw [measureReal_compl (hGoodOn k),measureReal_univ_eq_one]
    have h := calc
      p k ≤ P.real (Raw k) := hRaw k
      _ ≤ P.real (((Z k) ⁻¹' Good k) ∪ Err k) := measureReal_mono (hLower k)
      _ ≤ P.real ((Z k) ⁻¹' Good k) + P.real (Err k) := measureReal_union_le _ _
      _ ≤ P.real ((Z k) ⁻¹' Good k) + ε k := add_le_add_left (hErr k) _
    linarith only [h]
  have hProd : P.real (⋂ k, Bad k) = ∏ k, P.real (Bad k) := by
    have h := hInd.measure_inter_preimage_eq_mul (Finset.univ : Finset B)
      (sets:=fun k => (Good k)ᶜ) (fun k _ => (hGood k).compl)
    have h' : P (⋂ k, Bad k) = ∏ k, P (Bad k) := by
      have he : (⋂ k ∈ (Finset.univ : Finset B), (Z k) ⁻¹' (Good k)ᶜ) =
          ⋂ k, Bad k := by
        ext ω
        simp only [Set.mem_iInter,Bad,Finset.mem_univ,true_implies]
      rw [he] at h
      exact h
    simp only [measureReal_def,h',ENNReal.toReal_prod]
  have hFail : Fail ⊆ (⋂ k, Bad k) ∪ ⋃ k, Err k := by
    intro ω h
    by_cases he : ω ∈ ⋃ k, Err k
    · exact Or.inr he
    · apply Or.inl
      apply Set.mem_iInter.mpr
      intro k
      have hε : gridErrorWeight (w k) (r k) (Y ω) (Z k ω) < τ k :=
        lt_of_not_ge (fun he' => he (Set.mem_iUnion.mpr ⟨k,he'⟩))
      intro hb
      have hB : 2*τ k ≤ gridApertureWeight (w k) (2*r k) (Z k ω) := hb
      have hA : gridApertureWeight (w k) (3*r k) (Y ω) < τ k := h k
      have hComp := gridAperture_le_remainder (w k) (hw k) (2*r k) (r k) (Z k ω) (Y ω)
      rw [show 2*r k+r k = 3*r k by ring,gridErrorWeight_swap] at hComp
      linarith only [hB,hA,hε,hComp]
  change P.real Fail ≤ _
  calc
    _ ≤ P.real ((⋂ k, Bad k) ∪ ⋃ k, Err k) := measureReal_mono hFail
    _ ≤ P.real (⋂ k, Bad k) + P.real (⋃ k, Err k) := measureReal_union_le _ _
    _ ≤ (∏ k : B, (1-p k+ε k)) + (∑ k : B, ε k) := by
      apply add_le_add
      · rw [hProd]
        exact Finset.prod_le_prod (fun _ _ => measureReal_nonneg) (fun k _ => hBad k)
      · exact (measureReal_iUnion_fintype_le Err).trans (Finset.sum_le_sum (fun k _ => hErr k))

end FiniteWindow
end
end HLYFrequencyLaw
end CriticalRange



open Set MeasureTheory ProbabilityTheory Function Matrix
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

/-- Normalized diagonal omission budget at an aperture upper radius R,
from the actual two cutoff integrals. -/
def apertureOmissionVariance (N : ℕ) (H A a b R : ℝ) : ℝ :=
  (((2*Real.pi)*R)^2*a^(2-2*H)*
    (∫ ξ : PittSpectralSpace N, HLYFrequencyTail.lowEnvelope H 1 ξ ∂volume)
    + 4*b^(-2*H)*
    (∫ ξ : PittSpectralSpace N, HLYFrequencyTail.highEnvelope H 1 ξ ∂volume))/A

def apertureWindowError {J : Type} [Fintype J] (N d q : ℕ) (H A a b R r τ : ℝ)
    (w : J → ℝ) : ℝ :=
  (∑ j : J × Fin d, w j.1*((Real.sqrt (apertureOmissionVariance N H A a b R))^q*
    standardAbsoluteMoment q/(r^q)))/τ

/-- Actual original-law finite window: no supplied Gaussian coupling,
independence, omitted-coordinate distribution, or error probabilities.
Only the one-radius marginal grid tail and its deterministic aperture
weights are data. One positive spectral normalization works for every
choice of anchors, grids, radii and band family. -/
theorem hly_original_weighted_finite_window_failure_uniform
    {N : ℕ} (hN : 0 < N) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
        {J B : Type} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
        (law : IsLiteralIsotropicFBMFiniteLaw P x H) (t : PittSpectralSpace N)
        (u : J → PittSpectralSpace N) (q : ℕ)
        (a b R r τ p : B → ℝ)
        (_ : ∀ k, 0 < a k) (_ : ∀ k, 0 < b k) (_ : ∀ k, 0 ≤ R k)
        (_ : ∀ k, 0 < r k) (_ : ∀ k, 0 < τ k)
        (_ : Pairwise (Disjoint on (fun k => HLYFrequencyTail.bandSet N (a k) (b k))))
        (w : B → J → ℝ) (_ : ∀ k j, 0 ≤ w k j)
        (_ : ∀ k j, 0 < w k j → ‖u j‖ ≤ R k)
        (_ : ∀ k : B, p k ≤ P.real {ω : Ω |
          3*τ k ≤ gridApertureWeight (w k) (r k) (hlyOriginalAnchoredGrid x t u ω)}),
        P.real {ω : Ω | ∀ k : B, gridApertureWeight (w k) (3*r k)
          (hlyOriginalAnchoredGrid x t u ω) < τ k} ≤
          (∏ k : B, (1-p k+apertureWindowError N d q H A (a k) (b k) (R k) (r k) (τ k) (w k))) +
          (∑ k : B, apertureWindowError N d q H A (a k) (b k) (R k) (r k) (τ k) (w k)) := by
  classical
  obtain ⟨A,hA,hUniform⟩ := hly_original_shared_band_remainder_gaussian_uniform hN hH hH₁
  refine ⟨A,hA,?_⟩
  intro Ω instΩ d J B instJ instDJ instB instDB P instP x hx law t u q a b R r τ p
    ha hb hR hr hτ hB w hw hSupport hRaw
  let T (k : B) := HLYFrequencyTail.bandSet N (a k) (b k)
  let S : Option B → Set (PittSpectralSpace N) := fun
    | none => (⋃ k, T k)ᶜ
    | some k => T k
  have hT (k : B) : MeasurableSet (T k) := HLYFrequencyTail.bandSet_measurable N (a k) (b k)
  have hS (k : Option B) : MeasurableSet (S k) := by
    cases k with
    | none => exact (MeasurableSet.iUnion hT).compl
    | some k => exact hT k
  have hD : Pairwise (Disjoint on S) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some k =>
        change Disjoint (⋃ l, T l)ᶜ (T k)
        exact Set.disjoint_left.mpr (fun z hz hz' => hz (Set.mem_iUnion.mpr ⟨k,hz'⟩))
    | some k =>
      cases j with
      | none =>
        change Disjoint (T k) (⋃ l, T l)ᶜ
        exact Set.disjoint_left.mpr (fun z hz hz' => hz' (Set.mem_iUnion.mpr ⟨k,hz⟩))
      | some l =>
        change Disjoint (T k) (T l)
        exact hB (fun h => hij (congrArg Option.some h))
  have hU : (⋃ k, S k) = Set.univ := by
    ext z
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    by_cases h : z ∈ (⋃ k, T k)
    · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
      exact ⟨some k,hk⟩
    · exact ⟨none,h⟩
  obtain ⟨L,hFactors,hBands,hCommon,hG⟩ := hUniform P x hx law t u S hS hD hU
  let I := J × Fin d
  let Q := normalRows (Option B) I
  let Y := spectralTotalSample L
  let O := hlyOriginalAnchoredGrid x t u
  let Z (k : B) := spectralBandSample L (some k)
  let ε (k : B) := apertureWindowError N d q H A (a k) (b k) (R k) (r k) (τ k) (w k)
  have hY : Measurable Y := spectralTotalSample_measurable L
  have hO : Measurable O := actualGrid_measurable x hx t u
  have hZ (k : B) : Measurable (Z k) :=
    (matrixGaussianRow_measurable (L (some k))).comp (measurable_pi_apply (some k))
  have hZInd : iIndepFun Z Q := iIndepFun.precomp (g := (Option.some : B → Option B))
    (fun _ _ h => Option.some.inj h) hBands
  have hTransport (E : Set (I → ℝ)) (hE : MeasurableSet E) :
      Q.real (Y ⁻¹' E) = P.real (O ⁻¹' E) := by
    have h' : Q.map Y = P.map O := hCommon
    have h : (Q.map Y) E = (P.map O) E :=
      congrArg (fun μ : Measure (I → ℝ) => μ E) h'
    rw [Measure.map_apply hY hE,Measure.map_apply hO hE] at h
    exact congrArg ENNReal.toReal h
  have hAux (k : B) : p k ≤ Q.real {z | 3*τ k ≤ gridApertureWeight (w k) (r k) (Y z)} := by
    let E : Set (I → ℝ) := {y | 3*τ k ≤ gridApertureWeight (w k) (r k) y}
    have he : MeasurableSet E :=
      measurableSet_le measurable_const (gridApertureWeight_measurable (w k) (r k))
    change p k ≤ Q.real (Y ⁻¹' E)
    rw [hTransport E he]
    exact hRaw k
  have hMoment : 0 ≤ standardAbsoluteMoment q :=
    integral_nonneg (fun x => pow_nonneg (norm_nonneg x) _)
  have hErr (k : B) :
      Q.real {z | τ k ≤ gridErrorWeight (w k) (r k) (Y z) (Z k z)} ≤ ε k := by
    let E (j : I) (z : Option B → I → ℝ) := Y z j - Z k z j
    have he (j : I) : Measurable (E j) :=
      ((measurable_pi_apply j).comp hY).sub ((measurable_pi_apply j).comp (hZ k))
    let v (j : I) : NNReal := Classical.choose (hG (some k) j.1 j.2)
    have hLaw (j : I) : Q.map (E j) = gaussianReal 0 (v j) :=
      (Classical.choose_spec (hG (some k) j.1 j.2)).1
    have hVar (j : I) (hwj : 0 < w k j.1) :
        (v j : ℝ) ≤ apertureOmissionVariance N H A (a k) (b k) (R k) := by
      have h := (Classical.choose_spec (hG (some k) j.1 j.2)).2.2
        (ha k) (hb k) (show S (some k) = HLYFrequencyTail.bandSet N (a k) (b k) by rfl)
      have hR' : (2*Real.pi)*‖u j.1‖ ≤ (2*Real.pi)*R k :=
        mul_le_mul_of_nonneg_left (hSupport k j.1 hwj) (by positivity)
      have hLow : 0 ≤ (a k)^(2-2*H) *
          (∫ ξ : PittSpectralSpace N, HLYFrequencyTail.lowEnvelope H 1 ξ ∂volume) :=
        mul_nonneg (Real.rpow_nonneg (ha k).le _) (integral_nonneg (fun ξ => by
          unfold HLYFrequencyTail.lowEnvelope
          exact Set.indicator_nonneg
            (fun z _ => mul_nonneg (sq_nonneg ‖z‖)
              (pitt_spectral_weight_nonneg N H (norm_nonneg z))) ξ))
      refine h.trans (div_le_div_of_nonneg_right (add_le_add_right ?_ _) hA.le)
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR' 2) hLow
    have hMark := gaussianDiscardedWeight_markov Q (fun j : I => w k j.1)
      (fun j => hw k j.1) E he v hLaw q (hr k) (τ k)
    apply (le_div_iff₀ (hτ k)).2
    rw [mul_comm]
    calc
      _ ≤ ∑ j : I, w k j.1*((Real.sqrt (v j:ℝ))^q*standardAbsoluteMoment q/(r k)^q) := by
        simpa only [gridErrorWeight_eq_discard,E] using hMark
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        by_cases hj : w k j.1 = 0
        · simp only [hj,zero_mul,le_refl]
        · apply mul_le_mul_of_nonneg_left _ (hw k j.1)
          apply div_le_div_of_nonneg_right _ (pow_nonneg (hr k).le q)
          apply mul_le_mul_of_nonneg_right _ hMoment
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
            (hVar j (lt_of_le_of_ne (hw k j.1) (Ne.symm hj)))) q
  have h := gridAperture_independent_window_failure Q Y Z hZ hZInd w hw r τ p ε hAux hErr
  let F : Set (I → ℝ) := {y | ∀ k, gridApertureWeight (w k) (3*r k) y < τ k}
  have hf : MeasurableSet F := by
    have he : F = ⋂ k, {y | gridApertureWeight (w k) (3*r k) y < τ k} := by
      ext y
      simp only [F,Set.mem_setOf_eq,Set.mem_iInter] <;> rfl
    rw [he]
    exact MeasurableSet.iInter (fun k => measurableSet_lt
      (gridApertureWeight_measurable (w k) (3*r k)) measurable_const)
  change Q.real (Y ⁻¹' F) ≤ _ at h
  rw [hTransport F hf] at h
  exact h

end
end HLYFrequencyLaw
end CriticalRange

#check CriticalRange.HLYFrequencyLaw.hly_original_weighted_finite_window_failure_uniform
#print axioms CriticalRange.HLYFrequencyLaw.hly_original_weighted_finite_window_failure_uniform


/-! Source-only resume r4 binds aperture-mass cancellation to the displayed toReal factor.
This exact R4 candidate has not been elaborated or kernel-checked. -/

open Set MeasureTheory ProbabilityTheory Function
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYParameterSampling
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

def empirical {m : ℕ} (F : Ω × T → ℝ) (g : Fin m → T) (ω : Ω) : ℝ :=
  (m:ℝ)⁻¹ * ∑ i, F (ω,g i)

def continuum (ν : Measure T) (F : Ω × T → ℝ) (ω : Ω) : ℝ :=
  ∫ u, F (ω,u) ∂ν

private theorem empirical_measurable {m : ℕ} (F : Ω × T → ℝ) (hF : Measurable F) :
    Measurable (fun z : Ω × (Fin m → T) => empirical F z.2 z.1) := by
  unfold empirical
  refine measurable_const.mul (Finset.measurable_sum _ (fun i _ => hF.comp ?_))
  exact measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

private theorem continuum_measurable (ν : Measure T) [SFinite ν]
    (F : Ω × T → ℝ) (hF : Measurable F) : Measurable (continuum ν F) :=
  hF.stronglyMeasurable.integral_prod_right'.measurable

private theorem bounded_memLp {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] (F : E → ℝ) (hF : Measurable F)
    (H : ℝ) (hf : ∀ x, 0 ≤ F x ∧ F x ≤ H) (p : ENNReal) :
    MemLp F p P :=
  MemLp.of_bound hF.stronglyMeasurable.aestronglyMeasurable H
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]
      exact (hf x).2))

private theorem bounded_integrable {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsFiniteMeasure P] (F : E → ℝ) (hF : Measurable F)
    (H : ℝ) (hf : ∀ x, 0 ≤ F x ∧ F x ≤ H) : Integrable F P :=
  memLp_one_iff_integrable.mp (bounded_memLp P F hF H hf 1)

private theorem empirical_bounds {m : ℕ} (hm : 0 < m) (F : Ω × T → ℝ)
    (hf : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (g : Fin m → T) (ω : Ω) :
    0 ≤ empirical F g ω ∧ empirical F g ω ≤ 1 := by
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold empirical
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hmp.le) (Finset.sum_nonneg (fun i _ => (hf (ω,g i)).1))
  · calc
      _ ≤ (m:ℝ)⁻¹ * (∑ _ : Fin m, (1:ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (hf (ω,g i)).2))
          (inv_nonneg.mpr hmp.le)
      _ = _ := by simp [hmp.ne']

private theorem continuum_bounds (ν : Measure T) [IsProbabilityMeasure ν]
    (F : Ω × T → ℝ) (hF : Measurable F) (hf : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (ω : Ω) :
    0 ≤ continuum ν F ω ∧ continuum ν F ω ≤ 1 := by
  have hMeas : Measurable (fun u => F (ω,u)) := hF.comp (measurable_const.prodMk measurable_id)
  have hInt := bounded_integrable ν _ hMeas 1 (fun u => hf (ω,u))
  unfold continuum
  constructor
  · exact integral_nonneg (fun u => (hf (ω,u)).1)
  · calc
      _ ≤ ∫ _ : T, (1:ℝ) ∂ν := integral_mono hInt (integrable_const 1) (fun u => (hf (ω,u)).2)
      _ = _ := by simp

def productSamples (ν : Measure T) (m : ℕ) : Measure (Fin m → T) :=
  Measure.pi (fun _ : Fin m => ν)

instance productSamples_probability (ν : Measure T) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (productSamples ν m) := by
  unfold productSamples
  infer_instance

/-- Exact conditional mean and uniform mean-square error bound on the
parameter sample, given any fixed original path sample. -/
theorem empirical_centered_square_bound (ν : Measure T) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) (F : Ω × T → ℝ) (hF : Measurable F)
    (hf : ∀ z, 0 ≤ F z ∧ F z ≤ 1) (ω : Ω) :
    (∫ g, (empirical F g ω - continuum ν F ω)^2 ∂(productSamples ν m)) ≤ (m:ℝ)⁻¹ := by
  let P := productSamples ν m
  letI : IsProbabilityMeasure P := productSamples_probability ν m
  let f (u : T) := F (ω,u)
  let Y (i : Fin m) (g : Fin m → T) := f (g i)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hF' : Measurable f := hF.comp (measurable_const.prodMk measurable_id)
  have hY (i : Fin m) : Measurable (Y i) := hF'.comp (measurable_pi_apply i)
  have hLP (i : Fin m) : MemLp (Y i) 2 P :=
    bounded_memLp P _ (hY i) 1 (fun g => hf (ω,g i)) 2
  have hYP (i : Fin m) : MeasurePreserving (Function.eval i) P ν :=
    measurePreserving_eval (μ := fun _ : Fin m => ν) i
  have hYmean (i : Fin m) : (∫ g, Y i g ∂P) = continuum ν F ω := by
    have heval := hYP i
    -- Coordinate evaluation is measure-preserving, not a measurable equivalence.
    have hmap : (∫ u, f u ∂Measure.map (Function.eval i) P) =
        ∫ g, f ((Function.eval i) g) ∂P :=
      MeasureTheory.integral_map heval.aemeasurable hF'.stronglyMeasurable.aestronglyMeasurable
    rw [heval.map_eq] at hmap
    exact hmap.symm
  have hMean : (∫ g, empirical F g ω ∂P) = continuum ν F ω := by
    change (∫ g, (m:ℝ)⁻¹ * ∑ i, Y i g ∂P) = _
    rw [integral_const_mul,integral_finset_sum]
    · simp only [hYmean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,inv_mul_cancel₀ hmp.ne',one_mul]
    · exact fun i _ => bounded_integrable P _ (hY i) 1 (fun g => hf (ω,g i))
  have hInd : iIndepFun Y P :=
    iIndepFun_pi (μ := fun _ : Fin m => ν) (X := fun _ : Fin m => f)
      (fun _ => hF'.aemeasurable)
  have hVarSum : Var[fun g => ∑ i, Y i g;P] = ∑ i, Var[Y i;P] := by
    have hind : Set.Pairwise (↑(Finset.univ : Finset (Fin m))) (fun i j => IndepFun (Y i) (Y j) P) :=
      fun _ _ _ _ h => hInd.indepFun h
    have hsum : (fun g : Fin m → T => ∑ i, Y i g) = ∑ i, Y i := by
      funext g
      simp only [Finset.sum_apply]
    rw [hsum]
    exact IndepFun.variance_sum (s := (Finset.univ : Finset (Fin m)))
      (fun i _ => hLP i) hind
  have hFVar : Var[f;ν] ≤ 1 := by
    have hLPf := bounded_memLp ν f hF' 1 (fun u => hf (ω,u)) 2
    have hFpow : Integrable (fun u => f u ^ 2) ν := by
      apply bounded_integrable ν _ (hF'.pow_const 2) 1
      intro u
      constructor
      · exact sq_nonneg _
      · change F (ω,u)^2 ≤ 1
        have hpow : F (ω,u)^2 ≤ (1:ℝ)^2 :=
          pow_le_pow_left₀ (hf (ω,u)).1 (hf (ω,u)).2 (2:ℕ)
        simpa only [one_pow] using hpow
    have hFexpect : (∫ u, f u^2 ∂ν) ≤ 1 := by
      calc
        _ ≤ ∫ _ : T, (1:ℝ) ∂ν :=
          integral_mono hFpow (integrable_const 1) (fun u => by
            simpa only [one_pow] using pow_le_pow_left₀ (hf (ω,u)).1 (hf (ω,u)).2 2)
        _ = _ := by simp
    rw [variance_eq_sub hLPf]
    exact (sub_le_self _ (sq_nonneg _)).trans hFexpect
  have hYVar (i : Fin m) : Var[Y i;P] = Var[f;ν] :=
    (hYP i).variance_fun_comp hF'.aemeasurable
  have hSlice : Measurable (fun g : Fin m → T => (ω,g)) :=
    (measurable_const : Measurable (fun _ : Fin m → T => ω)).prodMk
      (measurable_id : Measurable (id : (Fin m → T) → (Fin m → T)))
  have hAvgM : Measurable (fun g : Fin m → T => empirical F g ω) :=
    (empirical_measurable (m := m) F hF).comp hSlice
  have hVar := variance_eq_integral (μ:=P) hAvgM.aemeasurable
  rw [hMean] at hVar
  change (∫ g, (empirical F g ω - continuum ν F ω)^2 ∂P) ≤ _
  rw [← hVar]
  change Var[fun g => (m:ℝ)⁻¹ * (∑ i, Y i g);P] ≤ _
  rw [variance_mul,hVarSum]
  have hs : (∑ i, Var[Y i;P]) ≤ (m:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin m, (1:ℝ) := Finset.sum_le_sum (fun i _ => (hYVar i).le.trans hFVar)
      _ = _ := by simp
  calc
    _ ≤ ((m:ℝ)⁻¹)^2 * (m:ℝ) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by
      rw [pow_two,mul_assoc,inv_mul_cancel₀ hmp.ne',mul_one]

variable {K : Type*} [Fintype K]

/-- One deterministic finite sample approximates finitely many literal
continuum apertures in mean square under the original sample law. No
regularity of the parameter sections is needed beyond measurability. -/
theorem exists_empirical_common_approximation (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure T) [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    (F : K → Ω × T → ℝ) (hF : ∀ k, Measurable (F k))
    (hf : ∀ k z, 0 ≤ F k z ∧ F k z ≤ 1) :
    ∃ g : Fin m → T, ∀ k,
      (∫ ω, (empirical (F k) g ω - continuum ν (F k) ω)^2 ∂P) ≤
        ((Fintype.card K:ℝ)+1)*(m:ℝ)⁻¹ := by
  let Q := productSamples ν m
  letI : IsProbabilityMeasure Q := productSamples_probability ν m
  let A (k : K) (z : Ω × (Fin m → T)) :=
    (empirical (F k) z.2 z.1 - continuum ν (F k) z.1)^2
  let V (k : K) (g : Fin m → T) := ∫ ω, A k (ω,g) ∂P
  let B (g : Fin m → T) := ∑ k, V k g
  let lim := ((Fintype.card K:ℝ)+1)*(m:ℝ)⁻¹
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hA (k : K) : Measurable (A k) :=
    ((empirical_measurable (m := m) (F k) (hF k)).sub
      ((continuum_measurable ν (F k) (hF k)).comp measurable_fst)).pow_const 2
  have hAbd (k : K) (z : Ω × (Fin m → T)) : 0 ≤ A k z ∧ A k z ≤ 1 := by
    have hx := empirical_bounds hm (F k) (hf k) z.2 z.1
    have hy := continuum_bounds ν (F k) (hF k) (hf k) z.1
    constructor
    · exact sq_nonneg _
    · have hh : |empirical (F k) z.2 z.1 - continuum ν (F k) z.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
      simpa only [A,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hAInt (k : K) : Integrable (A k) (P.prod Q) :=
    bounded_integrable (P.prod Q) _ (hA k) 1 (hAbd k)
  have hVInt (k : K) : Integrable (V k) Q := (hAInt k).integral_prod_right
  have hVnonneg (k : K) (g : Fin m → T) : 0 ≤ V k g :=
    integral_nonneg (fun ω => (hAbd k (ω,g)).1)
  have hBInt : Integrable B Q := integrable_finset_sum Finset.univ (fun k _ => hVInt k)
  have hLimit : (∫ g, B g ∂Q) ≤ (Fintype.card K:ℝ)*(m:ℝ)⁻¹ := by
    rw [show B = (fun g => ∑ k, V k g) by rfl,integral_finset_sum Finset.univ (fun k _ => hVInt k)]
    calc
      _ ≤ ∑ _ : K, (m:ℝ)⁻¹ := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        have e : (∫ g, V k g ∂Q) = ∫ ω, ∫ g, A k (ω,g) ∂Q ∂P :=
          (integral_integral_swap (f := fun ω g => A k (ω,g)) (hAInt k)).symm
        rw [e]
        calc
          _ ≤ ∫ _ : Ω, (m:ℝ)⁻¹ ∂P :=
            integral_mono (hAInt k).integral_prod_left (integrable_const _)
              (fun ω => empirical_centered_square_bound ν hm (F k) (hF k) (hf k) ω)
          _ = _ := by simp
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hex : ∃ g, B g ≤ lim := by
    by_contra h
    have hn (g : Fin m → T) : lim < B g := lt_of_not_ge (fun hg => h ⟨g,hg⟩)
    have hh : lim ≤ ∫ g, B g ∂Q := by
      calc
        lim = ∫ _ : Fin m → T, lim ∂Q := by simp
        _ ≤ _ := integral_mono (integrable_const lim) hBInt (fun g => (hn g).le)
    have hpos : 0 < (m:ℝ)⁻¹ := inv_pos.mpr hmp
    dsimp only [lim] at hh
    linarith only [hh,hLimit,hpos,add_mul (Fintype.card K:ℝ) 1 (m:ℝ)⁻¹]
  obtain ⟨g,hg⟩ := hex
  exact ⟨g,fun k => (Finset.single_le_sum (fun j _ => hVnonneg j g) (Finset.mem_univ k)).trans hg⟩

end
end HLYParameterSampling
end CriticalRange



open Set MeasureTheory ProbabilityTheory Function
open scoped BigOperators ProbabilityTheory

namespace CriticalRange
namespace HLYParameterSampling
noncomputable section

variable {Ω T K : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [Fintype K]

/-- One deterministic parameter grid controls the union of all errors,
with any prescribed original-law error probability. In the HLY
application K is the two radii on the same aperture subtype. -/
theorem exists_common_parameter_grid_with_small_bad_probability
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure T) [IsProbabilityMeasure ν]
    (F : K → Ω × T → ℝ) (hF : ∀ k, Measurable (F k))
    (hf : ∀ k z, 0 ≤ F k z ∧ F k z ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (m : ℕ), 0 < m ∧ ∃ g : Fin m → T,
      P.real {ω | ∃ k, δ ≤ |empirical (F k) g ω - continuum ν (F k) ω|} ≤ ε := by
  let n := (Fintype.card K : ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hδ₂ : 0 < δ^2 := sq_pos_of_pos hδ
  have hden : 0 < ε*δ^2 := mul_pos hε hδ₂
  obtain ⟨m,hm⟩ := exists_nat_gt (n^2/(ε*δ^2))
  have hmR : 0 < (m:ℝ) :=
    (div_nonneg (sq_nonneg _) hden.le).trans_lt hm
  have hmNat : 0 < m := by exact_mod_cast hmR
  obtain ⟨g,hM⟩ := exists_empirical_common_approximation P ν hmNat F hF hf
  refine ⟨m,hmNat,g,?_⟩
  let E (k : K) (ω : Ω) := empirical (F k) g ω - continuum ν (F k) ω
  let Bad (k : K) : Set Ω := {ω | δ ≤ |E k ω|}
  have hscale : n*(m:ℝ)⁻¹ ≤ δ^2*(ε/n) := by
    have h := (div_lt_iff₀ hden).1 hm
    calc
      _ = n/(m:ℝ) := by rw [div_eq_mul_inv]
      _ ≤ (δ^2*ε)/n := (div_le_div_iff₀ hmR hn).2 (by
        simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using h.le)
      _ = _ := by rw [mul_div_assoc]
  have hb (k : K) : P.real (Bad k) ≤ ε/n := by
    let C (k : K) (ω : Ω) := (E k ω)^2
    have hGrid : Measurable (fun ω : Ω => (ω,g)) :=
      (measurable_id : Measurable (id : Ω → Ω)).prodMk
        (measurable_const : Measurable (fun _ : Ω => g))
    have hMeas : Measurable (E k) :=
      ((empirical_measurable (m := m) (F k) (hF k)).comp hGrid).sub
        (continuum_measurable ν (F k) (hF k))
    have hBound (ω : Ω) : 0 ≤ C k ω ∧ C k ω ≤ 1 := by
      have hx := empirical_bounds hmNat (F k) (hf k) g ω
      have hy := continuum_bounds ν (F k) (hF k) (hf k) ω
      have ha : |E k ω| ≤ 1 := by
        change |empirical (F k) g ω - continuum ν (F k) ω| ≤ 1
        exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
      constructor
      · exact sq_nonneg _
      · have hpow : |E k ω|^2 ≤ (1:ℝ)^2 :=
          pow_le_pow_left₀ (abs_nonneg (E k ω)) ha (2:ℕ)
        simpa only [C,sq_abs,one_pow] using hpow
    have hCInt : Integrable (C k) P :=
      bounded_integrable P _ (hMeas.pow_const 2) 1 hBound
    have hsub : Bad k ⊆ {ω | δ^2 ≤ C k ω} := by
      intro ω hω
      have hh : δ ≤ |E k ω| := hω
      simpa only [C,sq_abs] using pow_le_pow_left₀ hδ.le hh 2
    apply (mul_le_mul_iff_right₀ hδ₂).mp
    calc
      _ ≤ δ^2*P.real {ω | δ^2 ≤ C k ω} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) hδ₂.le
      _ ≤ ∫ ω, C k ω ∂P := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (fun ω => (hBound ω).1)) hCInt _
      _ ≤ n*(m:ℝ)⁻¹ := hM k
      _ ≤ _ := hscale
  have hE : {ω | ∃ k, δ ≤ |empirical (F k) g ω-continuum ν (F k) ω|} = ⋃ k, Bad k := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Bad,E]
  rw [hE]
  calc
    _ ≤ ∑ k, P.real (Bad k) := measureReal_iUnion_fintype_le Bad
    _ ≤ ∑ _ : K, ε/n := Finset.sum_le_sum (fun k _ => hb k)
    _ ≤ ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn).2
      dsimp only [n]
      nlinarith only [hε]

end
end HLYParameterSampling
end CriticalRange



open Set MeasureTheory ProbabilityTheory Function
open scoped BigOperators ENNReal ProbabilityTheory

namespace CriticalRange
namespace HLYParameterSampling
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}
variable {K : Type*} [Fintype K]

def anchoredBoxHit
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin N)) (s : ℝ) (ω : Ω) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ c : Fin d, ‖x (ω,z) c - x (ω,t) c‖ ≤ s}

def originalClosedBoxApertureMass
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin N)) (R s : ℝ) (ω : Ω) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict (Metric.ball t R)).real
    (anchoredBoxHit x t s ω)

private theorem anchoredBoxHit_measurable
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (t : EuclideanSpace ℝ (Fin N)) (s : ℝ) (ω : Ω) : MeasurableSet (anchoredBoxHit x t s ω) := by
  let Q (c : Fin d) : Set (EuclideanSpace ℝ (Fin N)) :=
    {z | ‖x (ω,z) c - x (ω,t) c‖ ≤ s}
  have hcoord (c : Fin d) :
      Measurable (fun z : EuclideanSpace ℝ (Fin N) => x (ω,z) c - x (ω,t) c) :=
    ((PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) c).measurable.comp
      (hx.comp (measurable_const.prodMk measurable_id))).sub measurable_const
  have hQ : ∀ c : Fin d, MeasurableSet (Q c) :=
    fun c => measurableSet_le (hcoord c).norm measurable_const
  have he : anchoredBoxHit x t s ω = ⋂ c, Q c := by
    ext z
    simp only [anchoredBoxHit,Set.mem_setOf_eq,Set.mem_iInter,Q]
  rw [he]
  exact MeasurableSet.iInter hQ

/-- One deterministic grid on the actual aperture subtype, with the
literal original Lebesgue box-hit mass and simultaneous error control at
any fixed finite list of spatial radii. Shifting selected parameter
points to their offsets yields the finite observations in the common-law
packet, without choosing any parameter point outside the aperture. -/
theorem exists_original_box_aperture_grid_small_error
    (hN : 0 < N) (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (t : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) (s : K → ℝ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (m : ℕ), 0 < m ∧ ∃ g : Fin m → Metric.ball t R,
      let V := (volume : Measure (EuclideanSpace ℝ (Fin N))).real (Metric.ball t R)
      P.real {ω | ∃ k,
        δ ≤ |V * ((m:ℝ)⁻¹ * ∑ j : Fin m,
          (anchoredBoxHit x t (s k) ω).indicator (fun _ => (1:ℝ)) (g j : EuclideanSpace ℝ (Fin N)))
          - originalClosedBoxApertureMass x t R (s k) ω|} ≤ ε := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  let T := Metric.ball t R
  let V₀ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  let μ : Measure T := Measure.comap (fun z : T => (z:EuclideanSpace ℝ (Fin N))) V₀
  let V := V₀.real T
  let ν : Measure T := (V₀ T)⁻¹ • μ
  have hT : MeasurableSet T := Metric.isOpen_ball.measurableSet
  have hVol : 0 < V₀ T := Metric.measure_ball_pos V₀ t hR
  have hFin : V₀ T ≠ ∞ := measure_ball_ne_top
  have hV : 0 < V := ENNReal.toReal_pos hVol.ne' hFin
  have hμ : μ univ = V₀ T := by
    rw [show μ = Measure.comap (fun z : T => (z:EuclideanSpace ℝ (Fin N))) V₀ by rfl,
      _root_.comap_subtype_coe_apply hT,Set.image_univ,Subtype.range_coe]
  haveI : IsProbabilityMeasure ν := ⟨by
    change ((V₀ T)⁻¹ • μ) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,hμ,ENNReal.inv_mul_cancel hVol.ne' hFin]⟩
  let B (k : K) : Set (Ω × T) :=
    {y | ∀ c : Fin d, ‖x (y.1,(y.2:EuclideanSpace ℝ (Fin N))) c - x (y.1,t) c‖ ≤ s k}
  let F (k : K) : Ω × T → ℝ := (B k).indicator (fun _ => 1)
  have hXm : Measurable (fun y : Ω × T => x (y.1,(y.2:EuclideanSpace ℝ (Fin N)))) :=
    hx.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hXt : Measurable (fun y : Ω × T => x (y.1,t)) :=
    hx.comp (measurable_fst.prodMk measurable_const)
  have hB (k : K) : MeasurableSet (B k) := by
    have he : B k = ⋂ c : Fin d,
        {y : Ω × T | ‖x (y.1,(y.2:EuclideanSpace ℝ (Fin N))) c - x (y.1,t) c‖ ≤ s k} := by
      ext y
      simp only [B,Set.mem_iInter,Set.mem_setOf_eq]
    rw [he]
    refine MeasurableSet.iInter (fun c => measurableSet_le ?_ measurable_const)
    let f := PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) c
    exact ((f.measurable.comp hXm).sub (f.measurable.comp hXt)).norm
  have hF (k : K) : Measurable (F k) := measurable_const.indicator (hB k)
  have hf (k : K) (y : Ω × T) : 0 ≤ F k y ∧ F k y ≤ 1 := by
    by_cases h : y ∈ B k <;> simp [F,h]
  obtain ⟨m,hm,g,hg⟩ := exists_common_parameter_grid_with_small_bad_probability P ν F hF hf
    (div_pos hδ hV) hε
  refine ⟨m,hm,g,?_⟩
  have hFpoint (k : K) (ω : Ω) (z : T) :
      F k (ω,z) = (anchoredBoxHit x t (s k) ω).indicator (fun _ => (1:ℝ)) (z:EuclideanSpace ℝ (Fin N)) := by
    by_cases h : (z:EuclideanSpace ℝ (Fin N)) ∈ anchoredBoxHit x t (s k) ω
    · have h' : (ω,z) ∈ B k := h
      rw [show F k = (B k).indicator (fun _ => 1) by rfl,indicator_of_mem h',indicator_of_mem h]
    · have h' : (ω,z) ∉ B k := h
      rw [show F k = (B k).indicator (fun _ => 1) by rfl,indicator_of_notMem h',indicator_of_notMem h]
  have hMean (k : K) (ω : Ω) :
      V * continuum ν (F k) ω = originalClosedBoxApertureMass x t R (s k) ω := by
    let E := anchoredBoxHit x t (s k) ω
    let U : Set T := (fun z : T => (z:EuclideanSpace ℝ (Fin N))) ⁻¹' E
    have hE : MeasurableSet E := anchoredBoxHit_measurable x hx t (s k) ω
    have hU : MeasurableSet U := measurable_subtype_coe hE
    have heq : (fun z : T => F k (ω,z)) = U.indicator (fun _ => (1 : ℝ)) := by
      funext z
      rw [hFpoint k ω z]
      change E.indicator (fun _ => (1:ℝ)) (z : EuclideanSpace ℝ (Fin N)) =
        U.indicator (fun _ => (1:ℝ)) z
      by_cases h : (z:EuclideanSpace ℝ (Fin N)) ∈ E
      · have hU' : z ∈ U := h
        rw [indicator_of_mem h,indicator_of_mem hU']
      · have hU' : z ∉ U := h
        rw [indicator_of_notMem h,indicator_of_notMem hU']
    have himg : (fun z : T => (z:EuclideanSpace ℝ (Fin N))) '' U = E ∩ T := by
      ext z
      constructor
      · rintro ⟨u,hu,hu'⟩
        subst z
        exact ⟨hu,u.property⟩
      · intro hz
        exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩
    change V * (∫ z, F k (ω,z) ∂ν) = (V₀.restrict T).real E
    have hIndInt : (∫ z : T, U.indicator (fun _ : T => (1:ℝ)) z ∂ν) = ν.real U := by
      simpa only [smul_eq_mul,mul_one] using
        (MeasureTheory.integral_indicator_const (μ := ν) (1:ℝ) hU)
    rw [heq,hIndInt]
    change (V₀ T).toReal * (((V₀ T)⁻¹ • μ) U).toReal = (V₀.restrict T E).toReal
    have hVreal : (V₀ T).toReal ≠ 0 := by
      change V ≠ 0
      exact hV.ne'
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      Measure.restrict_apply hE,← mul_assoc,mul_inv_cancel₀ hVreal,one_mul,
      show μ = Measure.comap (fun z : T => (z:EuclideanSpace ℝ (Fin N))) V₀ by rfl,
      _root_.comap_subtype_coe_apply hT,himg]
  have hEm (k : K) (ω : Ω) : empirical (F k) g ω =
      (m:ℝ)⁻¹ * ∑ j : Fin m,
        (anchoredBoxHit x t (s k) ω).indicator (fun _ => (1:ℝ)) (g j : EuclideanSpace ℝ (Fin N)) := by
    simp only [empirical,hFpoint]
  change P.real {ω | ∃ k, δ ≤ |V * ((m:ℝ)⁻¹ * ∑ j : Fin m,
      (anchoredBoxHit x t (s k) ω).indicator (fun _ => (1:ℝ)) (g j : EuclideanSpace ℝ (Fin N)))
      - originalClosedBoxApertureMass x t R (s k) ω|} ≤ ε
  have hmSet : {ω | ∃ k, δ ≤ |V * ((m:ℝ)⁻¹ * ∑ j : Fin m,
      (anchoredBoxHit x t (s k) ω).indicator (fun _ => (1:ℝ)) (g j : EuclideanSpace ℝ (Fin N)))
      - originalClosedBoxApertureMass x t R (s k) ω|} =
      {ω | ∃ k, δ/V ≤ |empirical (F k) g ω-continuum ν (F k) ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    refine exists_congr (fun k => ?_)
    rw [← hEm k ω,← hMean k ω,← mul_sub,abs_mul,abs_of_nonneg hV.le,div_le_iff₀ hV,mul_comm V]
  rw [hmSet]
  exact hg

end
end HLYParameterSampling
end CriticalRange

#print axioms CriticalRange.HLYParameterSampling.empirical_centered_square_bound
#print axioms CriticalRange.HLYParameterSampling.exists_common_parameter_grid_with_small_bad_probability
#check CriticalRange.HLYParameterSampling.exists_original_box_aperture_grid_small_error
#print axioms CriticalRange.HLYParameterSampling.exists_original_box_aperture_grid_small_error


open Set MeasureTheory ProbabilityTheory Function Matrix
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace ENNReal

namespace CriticalRange
namespace HLYFrequencyLaw
noncomputable section

def originalContinuumWindowError {B : Type} (N d q : ℕ) (H A : ℝ)
    (t : PittSpectralSpace N) (a b R r τ : B → ℝ) (k : B) : ℝ :=
  (d:ℝ)*((volume : Measure (PittSpectralSpace N)).real (Metric.ball t (R k)))*
    ((Real.sqrt (apertureOmissionVariance N H A (a k) (b k) (R k)))^q*
      standardAbsoluteMoment q/(r k)^q)/(τ k)

/-- True original continuum aperture mass on one finite multiscale
window. Both directions between literal volume and empirical weighted
mass are paid for by the same deterministic common grids. The hypotheses
are only deterministic spectral/aperture data and the one-scale raw
marginal lower probabilities; no supplied independence or cover. -/
theorem hly_original_continuum_box_window_failure_uniform
    {N : ℕ} (hN : 0 < N) {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {B : Type} [Fintype B] [DecidableEq B]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (x : Ω × PittSpectralSpace N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
        (law : IsLiteralIsotropicFBMFiniteLaw P x H) (t : PittSpectralSpace N) (q : ℕ)
        (a b R r τ p ξ : B → ℝ)
        (_ : ∀ k, 0 < a k) (_ : ∀ k, 0 < b k) (_ : ∀ k, 0 < R k)
        (_ : ∀ k, 0 < r k) (_ : ∀ k, 0 < τ k) (_ : ∀ k, 0 < ξ k)
        (_ : Pairwise (Disjoint on (fun k => HLYFrequencyTail.bandSet N (a k) (b k))))
        (_ : ∀ k, p k ≤ P.real {ω |
          4*τ k ≤ HLYParameterSampling.originalClosedBoxApertureMass x t (R k) (r k) ω}),
        P.real {ω | ∀ k, HLYParameterSampling.originalClosedBoxApertureMass
          x t (R k) (3*r k) ω < τ k/2} ≤
          (∏ k : B, (1 - (p k - ξ k) +
            originalContinuumWindowError N d q H A t a b R r τ k)) +
          (∑ k : B, originalContinuumWindowError N d q H A t a b R r τ k) +
          ∑ k : B, ξ k := by
  classical
  obtain ⟨A,hA,hWindow⟩ := hly_original_weighted_finite_window_failure_uniform hN hH hH₁
  refine ⟨A,hA,?_⟩
  intro Ω instΩ d B instB instDB P instP x hx law t q a b R r τ p ξ
    ha hb hR hr hτ hξ hD hRaw
  let s (k : B) (i : Fin 2) : ℝ := if i=0 then r k else 3*r k
  let C (k : B) (i : Fin 2) (ω : Ω) : ℝ :=
    HLYParameterSampling.originalClosedBoxApertureMass x t (R k) (s k i) ω
  let V (k : B) : ℝ :=
    (volume : Measure (PittSpectralSpace N)).real (Metric.ball t (R k))
  have hSample (k : B) :=
    HLYParameterSampling.exists_original_box_aperture_grid_small_error hN P x hx t
      (hR k) (s k) (half_pos (hτ k)) (hξ k)
  choose m hm g hg using hSample
  let J := Σ k : B, Fin (m k)
  let u (j : J) : PittSpectralSpace N := (g j.1 j.2 : PittSpectralSpace N)-t
  let w (k : B) (j : J) : ℝ := if j.1=k then V k/(m k:ℝ) else 0
  let Y := hlyOriginalAnchoredGrid x t u
  let G (k : B) (i : Fin 2) (ω : Ω) := gridApertureWeight (w k) (s k i) (Y ω)
  have hw (k : B) (j : J) : 0 ≤ w k j := by
    change 0 ≤ (if j.1=k then V k/(m k:ℝ) else 0)
    split
    · exact div_nonneg measureReal_nonneg (Nat.cast_nonneg _)
    · exact le_rfl
  have hAperture (k : B) (j : J) (h : 0 < w k j) : ‖u j‖ ≤ R k := by
    have he : j.1=k := by
      by_contra hne
      change 0 < (if j.1=k then V k/(m k:ℝ) else 0) at h
      have h0 : (0 : ℝ) < 0 := by simpa only [if_neg hne] using h
      exact (lt_irrefl 0) h0
    rw [← he]
    have hj := (g j.1 j.2).property
    exact le_of_lt (by simpa only [Metric.mem_ball,dist_eq_norm,u] using hj)
  have hWeight (k : B) : ∑ j : J, w k j = V k := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp only [w,if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hM : (m k:ℝ) ≠ 0 := by exact_mod_cast (hm k).ne'
      field_simp [hM] <;> ring
    · intro l _ hl
      simp only [w,if_neg hl,Finset.sum_const_zero]
    · exact fun h => (h (Finset.mem_univ k)).elim
  have hPt (l : B) (j : Fin (m l)) (c : Fin d) (ω : Ω) :
      Y ω (⟨l,j⟩,c) =
      x (ω,(g l j : PittSpectralSpace N)) c - x (ω,t) c := by
    simp only [Y,hlyOriginalAnchoredGrid,literalAnchoredFBMCoordinate,Pi.sub_apply,
      literalFBMCoordinate,u]
    rw [show t+((g l j : PittSpectralSpace N)-t)=(g l j : PittSpectralSpace N) by abel]
  have hGrid (k : B) (i : Fin 2) (ω : Ω) :
      G k i ω = V k * ((m k:ℝ)⁻¹*∑ j : Fin (m k),
        (HLYParameterSampling.anchoredBoxHit x t (s k i) ω).indicator
          (fun _ => (1:ℝ)) (g k j : PittSpectralSpace N)) := by
    let F : Set J := {j | ∀ c : Fin d, ‖Y ω (j,c)‖ ≤ s k i}
    let E := HLYParameterSampling.anchoredBoxHit x t (s k i) ω
    change (∑ j : J, w k j * F.indicator (fun _ => (1:ℝ)) j) =
      V k * ((m k:ℝ)⁻¹*∑ j : Fin (m k), E.indicator (fun _ => (1:ℝ)) (g k j : PittSpectralSpace N))
    have hI (j : Fin (m k)) : F.indicator (fun _ => (1:ℝ)) ⟨k,j⟩ =
        E.indicator (fun _ => (1:ℝ)) (g k j : PittSpectralSpace N) := by
      have hMem : (⟨k,j⟩ : J) ∈ F ↔ (g k j : PittSpectralSpace N) ∈ E := by
        change (∀ c : Fin d, ‖Y ω (⟨k,j⟩,c)‖ ≤ s k i) ↔
          (∀ c : Fin d,
            ‖x (ω,(g k j : PittSpectralSpace N)) c-x (ω,t) c‖ ≤ s k i)
        constructor
        · intro h c
          exact Eq.mp (congrArg (fun v : ℝ => ‖v‖ ≤ s k i) (hPt k j c ω)) (h c)
        · intro h c
          exact Eq.mpr (congrArg (fun v : ℝ => ‖v‖ ≤ s k i) (hPt k j c ω)) (h c)
      by_cases h : (⟨k,j⟩ : J) ∈ F
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hMem.mp h)]
      · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun he => h (hMem.mpr he))]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp only [w,if_pos rfl,hI,← Finset.mul_sum,div_eq_mul_inv,mul_assoc]
    · intro l _ hl
      simp only [w,if_neg hl,zero_mul,Finset.sum_const_zero]
    · exact fun h => (h (Finset.mem_univ k)).elim
  let Bad (k : B) : Set Ω := {ω | ∃ i : Fin 2, τ k/2 ≤ |G k i ω-C k i ω|}
  have hBad (k : B) : P.real (Bad k) ≤ ξ k := by
    simpa only [Bad,C,V,← hGrid] using hg k
  have hStart (k : B) : s k 0 = r k := by simp [s]
  have hEnd (k : B) : s k 1 = 3*r k := by simp [s,show (1:Fin 2) ≠ 0 by decide]
  have hGridRaw (k : B) :
      p k-ξ k ≤ P.real {ω | 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω)} := by
    let S : Set Ω := {ω | 4*τ k ≤ HLYParameterSampling.originalClosedBoxApertureMass
      x t (R k) (r k) ω}
    let U : Set Ω := {ω | 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω)}
    have hSub : S ⊆ U ∪ Bad k := by
      intro ω hω
      by_cases he : ω ∈ Bad k
      · exact Or.inr he
      · apply Or.inl
        have hd : |G k 0 ω-C k 0 ω| < τ k/2 :=
          lt_of_not_ge (fun hh => he ⟨0,hh⟩)
        have hC : 4*τ k ≤ C k 0 ω := by simpa only [C,hStart] using hω
        have hLower := (abs_lt.mp hd).1
        change 3*τ k ≤ gridApertureWeight (w k) (r k) (Y ω)
        have hG : G k 0 ω = gridApertureWeight (w k) (r k) (Y ω) := by simp only [G,hStart]
        rw [← hG]
        linarith only [hLower,hC,hτ k]
    have h := calc
      p k ≤ P.real S := hRaw k
      _ ≤ P.real (U ∪ Bad k) := measureReal_mono hSub
      _ ≤ P.real U+P.real (Bad k) := measureReal_union_le _ _
      _ ≤ P.real U+ξ k := add_le_add_left (hBad k) _
    change p k-ξ k ≤ P.real U
    linarith only [h]
  have hGridFail := hWindow P x hx law t u q a b R r τ (fun k => p k-ξ k)
    ha hb (fun k => (hR k).le) hr hτ hD w hw hAperture hGridRaw
  let Z : Set Ω := {ω | ∀ k, gridApertureWeight (w k) (3*r k) (Y ω) < τ k}
  let U : Set Ω := {ω | ∀ k, HLYParameterSampling.originalClosedBoxApertureMass
    x t (R k) (3*r k) ω < τ k/2}
  have hSub : U ⊆ Z ∪ ⋃ k, Bad k := by
    intro ω hω
    by_cases he : ω ∈ ⋃ k, Bad k
    · exact Or.inr he
    · apply Or.inl
      intro k
      have hd : |G k 1 ω-C k 1 ω| < τ k/2 :=
        lt_of_not_ge (fun hh => he (Set.mem_iUnion.mpr ⟨k,⟨1,hh⟩⟩))
      have hC : C k 1 ω < τ k/2 := by simpa only [C,hEnd] using hω k
      have hUpper := (abs_lt.mp hd).2
      change gridApertureWeight (w k) (3*r k) (Y ω) < τ k
      have hG : G k 1 ω = gridApertureWeight (w k) (3*r k) (Y ω) := by simp only [G,hEnd]
      rw [← hG]
      linarith only [hUpper,hC]
  have hBudget (k : B) :
      apertureWindowError N d q H A (a k) (b k) (R k) (r k) (τ k) (w k) =
        originalContinuumWindowError N d q H A t a b R r τ k := by
    let Q := (Real.sqrt (apertureOmissionVariance N H A (a k) (b k) (R k)))^q*
      standardAbsoluteMoment q/(r k)^q
    change (∑ j : J × Fin d, w k j.1*Q)/(τ k) = (d:ℝ)*V k*Q/(τ k)
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = ((d:ℝ)*((∑ j : J, w k j)*Q))/(τ k) := by
        congr 1
        rw [Finset.sum_mul,Finset.mul_sum] <;>
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [hWeight,mul_assoc]
  simp only [hBudget] at hGridFail
  change P.real U ≤ _
  calc
    _ ≤ P.real (Z ∪ ⋃ k, Bad k) := measureReal_mono hSub
    _ ≤ P.real Z + P.real (⋃ k, Bad k) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hGridFail
      ((measureReal_iUnion_fintype_le Bad).trans (Finset.sum_le_sum (fun k _ => hBad k)))

end
end HLYFrequencyLaw
end CriticalRange

#check CriticalRange.HLYFrequencyLaw.hly_original_continuum_box_window_failure_uniform
#print axioms CriticalRange.HLYFrequencyLaw.hly_original_continuum_box_window_failure_uniform
