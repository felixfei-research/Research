import FBMEndpointDecay
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
The true fast OU endpoint likelihood in its ± eigencoordinates,
using precisions 1/(1±exp(-λ_n s)). Exact normalization and real moments
include inverse moments; these are the factors for the infinite fast
Gaussian likelihood and two actual slow conditional changes.
-/

noncomputable section
set_option maxHeartbeats 650000
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PositiveHurstFBM

def precisionLikelihood (a x : ℝ) : ℝ :=
  Real.sqrt a * Real.exp ((1-a)*x^2/2)

def momentPrecision (a p : ℝ) : ℝ := 1-p*(1-a)

theorem precisionLikelihood_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < precisionLikelihood a x :=
  mul_pos (Real.sqrt_pos.2 ha) (Real.exp_pos _)

theorem measurable_precisionLikelihood (a : ℝ) : Measurable (precisionLikelihood a) := by
  unfold precisionLikelihood
  fun_prop

private theorem pdfReal_precisionLikelihood {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianPDFReal 0 1 x * precisionLikelihood a x =
      gaussianPDFReal 0 (⟨a⁻¹, inv_nonneg.mpr ha.le⟩ : ℝ≥0) x := by
  simp only [gaussianPDFReal, precisionLikelihood, NNReal.coe_one, NNReal.coe_mk, mul_one, sub_zero]
  rw [Real.sqrt_mul (show 0 ≤ 2*Real.pi from by positivity), Real.sqrt_inv, mul_inv_rev, inv_inv,
    mul_mul_mul_comm, ← Real.exp_add]
  have he : -x^2 / 2 + (1-a)*x^2/2 = -x^2/(2*a⁻¹) := by
    field_simp [ha.ne'] <;> ring
  rw [he,mul_comm (Real.sqrt a)]

theorem precisionLikelihood_withDensity {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (precisionLikelihood a x)) =
      gaussianReal 0 (⟨a⁻¹, inv_nonneg.mpr ha.le⟩ : ℝ≥0) := by
  have hn : (⟨a⁻¹, inv_nonneg.mpr ha.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact (inv_ne_zero ha.ne') (congrArg NNReal.toReal h)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hn,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_precisionLikelihood a).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), pdfReal_precisionLikelihood ha x]

theorem integral_precisionLikelihood_rpow {a p : ℝ} (ha : 0 < a)
    (hd : 0 < momentPrecision a p) :
    (∫ x, (precisionLikelihood a x)^p ∂(gaussianReal 0 1)) =
      (Real.sqrt a)^p / Real.sqrt (momentPrecision a p) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have he : (fun x ↦ gaussianPDFReal 0 1 x • (precisionLikelihood a x)^p) =
      (fun x ↦ ((Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt a)^p) *
        Real.exp (-(momentPrecision a p/2)*x^2)) := by
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, precisionLikelihood, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul,
      mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    unfold momentPrecision
    ring
  rw [he,integral_const_mul,integral_gaussian]
  have hr : Real.sqrt (Real.pi/(momentPrecision a p/2)) =
      Real.sqrt (2*Real.pi) / Real.sqrt (momentPrecision a p) := by
    rw [← Real.sqrt_div (show 0 ≤ 2*Real.pi from by positivity)]
    congr 1
    field_simp [hd.ne'] <;> ring
  rw [hr]
  have h0 : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1 : Real.sqrt (momentPrecision a p) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  field_simp [h0,h1] <;> ring

def endpointPairDiagonalLikelihood (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  precisionLikelihood (1+r)⁻¹ z.1 * precisionLikelihood (1-r)⁻¹ z.2

theorem measurable_endpointPairDiagonalLikelihood (r : ℝ) :
    Measurable (endpointPairDiagonalLikelihood r) :=
  ((measurable_precisionLikelihood _).comp measurable_fst).mul
    ((measurable_precisionLikelihood _).comp measurable_snd)

def fastEndpointR (H : PositiveHurst) (s : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-fastRate H.h n*s)

theorem fastEndpointR_pos (H : PositiveHurst) (s : ℝ) (n : ℕ) :
    0 < fastEndpointR H s n := Real.exp_pos _

theorem fastEndpointR_lt_one (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    fastEndpointR H s n < 1 :=
  Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (neg_neg_of_pos (paper_rate_fast_pos H n)) hs)

theorem fastEndpoints_actualPairCov (H : PositiveHurst) {s : ℝ} (hs : 0 ≤ s)
    (i : Bool) (n : ℕ) :
    ⟪aggregateFast H i n 0, aggregateFast H i n s⟫_ℝ = fastEndpointR H s n := by
  rw [aggregateFast_cov]
  simp [fastEndpointR,abs_of_nonneg hs]

def fastEndpointDiagonalLikelihood (H : PositiveHurst) (s : ℝ) (n : ℕ) : ℝ × ℝ → ℝ :=
  endpointPairDiagonalLikelihood (fastEndpointR H s n)

theorem endpointPairDiagonalLikelihood_withDensity {r : ℝ} (hr : -1 < r ∧ r < 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
      (fun z ↦ ENNReal.ofReal (endpointPairDiagonalLikelihood r z)) =
      (gaussianReal 0 ⟨1+r,by linarith [hr.1]⟩).prod
        (gaussianReal 0 ⟨1-r,by linarith [hr.2]⟩) := by
  have hp : 0 < (1+r)⁻¹ := inv_pos.mpr (by linarith [hr.1])
  have hm : 0 < (1-r)⁻¹ := inv_pos.mpr (by linarith [hr.2])
  have hP := precisionLikelihood_withDensity hp
  have hM := precisionLikelihood_withDensity hm
  simp only [inv_inv] at hP hM
  rw [← hP, ← hM, MeasureTheory.prod_withDensity
    (measurable_precisionLikelihood _).ennreal_ofReal
    (measurable_precisionLikelihood _).ennreal_ofReal]
  congr 1
  funext z
  exact ENNReal.ofReal_mul (precisionLikelihood_pos hp z.1).le

def fastEndpointPlus (H : PositiveHurst) (i : Bool) (n : ℕ) (s : ℝ) : WhiteChannels :=
  (Real.sqrt 2)⁻¹ • (aggregateFast H i n 0 + aggregateFast H i n s)

def fastEndpointMinus (H : PositiveHurst) (i : Bool) (n : ℕ) (s : ℝ) : WhiteChannels :=
  (Real.sqrt 2)⁻¹ • (aggregateFast H i n 0 - aggregateFast H i n s)

theorem fastEndpoint_diagonal_exact (H : PositiveHurst) (i : Bool) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖fastEndpointPlus H i n s‖^2 = 1+fastEndpointR H s n ∧
      ‖fastEndpointMinus H i n s‖^2 = 1-fastEndpointR H s n ∧
      ⟪fastEndpointPlus H i n s, fastEndpointMinus H i n s⟫_ℝ = 0 := by
  let x := aggregateFast H i n 0
  let y := aggregateFast H i n s
  have hx : ‖x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [x,aggregateFast_cov]
  have hy : ‖y‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [y,aggregateFast_cov]
  have hxy : ⟪x,y⟫_ℝ = fastEndpointR H s n := fastEndpoints_actualPairCov H hs i n
  let d : ℝ := (Real.sqrt 2)⁻¹
  have hd : d^2 = 1/2 := by
    rw [show d = (Real.sqrt 2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change ‖d • (x+y)‖^2 = 1+fastEndpointR H s n ∧
    ‖d • (x-y)‖^2 = 1-fastEndpointR H s n ∧ ⟪d • (x+y),d • (x-y)⟫_ℝ = 0
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hd,norm_add_sq_real,hx,hy,hxy]
    ring
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hd,norm_sub_sq_real,hx,hy,hxy]
    ring
  · simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,
      real_inner_self_eq_norm_sq,hx,hy,hxy]
    rw [(real_inner_comm x y).trans hxy]
    ring

private theorem momentPrecision_inv_pos {r p : ℝ} (hr : -1 < r ∧ r < 1)
    (hp : |(p-1)*r| < 1) :
    0 < momentPrecision (1+r)⁻¹ p ∧ 0 < momentPrecision (1-r)⁻¹ p := by
  have hP : 0 < 1+r := by linarith [hr.1]
  have hM : 0 < 1-r := by linarith [hr.2]
  have heP : momentPrecision (1+r)⁻¹ p = (1-(p-1)*r)/(1+r) := by
    unfold momentPrecision
    field_simp [hP.ne'] <;> ring
  have heM : momentPrecision (1-r)⁻¹ p = (1+(p-1)*r)/(1-r) := by
    unfold momentPrecision
    field_simp [hM.ne'] <;> ring
  rw [heP,heM]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  exact ⟨div_pos (by linarith) hP,div_pos (by linarith) hM⟩

theorem integral_endpointPairDiagonalLikelihood_rpow {r p : ℝ} (hr : -1 < r ∧ r < 1)
    (hp : |(p-1)*r| < 1) :
    (∫ z : ℝ × ℝ, (endpointPairDiagonalLikelihood r z)^p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ((Real.sqrt ((1+r)⁻¹))^p / Real.sqrt (momentPrecision (1+r)⁻¹ p)) *
      ((Real.sqrt ((1-r)⁻¹))^p / Real.sqrt (momentPrecision (1-r)⁻¹ p)) := by
  have hP : 0 < (1+r)⁻¹ := inv_pos.mpr (by linarith [hr.1])
  have hM : 0 < (1-r)⁻¹ := inv_pos.mpr (by linarith [hr.2])
  obtain ⟨hP',hM'⟩ := momentPrecision_inv_pos hr hp
  have he : (fun z : ℝ × ℝ ↦ (endpointPairDiagonalLikelihood r z)^p) =
      fun z ↦ (precisionLikelihood (1+r)⁻¹ z.1)^p * (precisionLikelihood (1-r)⁻¹ z.2)^p := by
    funext z
    exact Real.mul_rpow (precisionLikelihood_pos hP z.1).le (precisionLikelihood_pos hM z.2).le
  rw [he, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun x : ℝ ↦ (precisionLikelihood (1+r)⁻¹ x)^p)
    (fun y : ℝ ↦ (precisionLikelihood (1-r)⁻¹ y)^p),
    integral_precisionLikelihood_rpow hP hP', integral_precisionLikelihood_rpow hM hM']

theorem integral_fastEndpointDiagonalLikelihood_rpow (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (n : ℕ) {p : ℝ} (hp : |(p-1)*fastEndpointR H s n| < 1) :
    (∫ z : ℝ × ℝ, (fastEndpointDiagonalLikelihood H s n z)^p ∂
      ((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ((Real.sqrt ((1+fastEndpointR H s n)⁻¹))^p /
        Real.sqrt (momentPrecision (1+fastEndpointR H s n)⁻¹ p)) *
      ((Real.sqrt ((1-fastEndpointR H s n)⁻¹))^p /
        Real.sqrt (momentPrecision (1-fastEndpointR H s n)⁻¹ p)) :=
  integral_endpointPairDiagonalLikelihood_rpow
    ⟨(by norm_num : (-1 : ℝ) < 0).trans (fastEndpointR_pos H s n),fastEndpointR_lt_one H hs n⟩ hp

#print axioms precisionLikelihood_withDensity
#print axioms integral_precisionLikelihood_rpow
#print axioms fastEndpoint_diagonal_exact
#print axioms endpointPairDiagonalLikelihood_withDensity
#print axioms integral_fastEndpointDiagonalLikelihood_rpow

end PositiveHurstFBM
