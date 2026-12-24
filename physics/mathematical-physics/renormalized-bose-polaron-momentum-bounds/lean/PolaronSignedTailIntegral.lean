import PolaronSignedMomentum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
namespace BosePolaronActual

/-- Integrals of the radial tails appearing after angular integration in
Eq.(signedtail): the two e-dependent powers are exact. -/
theorem actual_uv_radial_powers (R s : ℝ) (hR : 0<R) (hs : 0<s) :
    (∫ r : ℝ in Ioi R, r^(-1-2*s:ℝ))=R^(-2*s:ℝ)/(2*s) ∧
    (∫ r : ℝ in Ioi R, r^(-1-4*s:ℝ))=R^(-4*s:ℝ)/(4*s) := by
  constructor
  · rw [integral_Ioi_rpow_of_lt (show -1-2*s< -1 by linarith) hR]
    rw [show -1-2*s+1 = -2*s by ring]
    field_simp [hs.ne'] <;> ring
  · rw [integral_Ioi_rpow_of_lt (show -1-4*s< -1 by linarith) hR]
    rw [show -1-4*s+1 = -4*s by ring]
    field_simp [hs.ne'] <;> ring

/-- True L² Cauchy-Schwarz for the actual f-y cross term (nonnegative
scalar representatives), with explicit square-root factors. -/
theorem actual_uv_cross_cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f y : X → ℝ) (hf : MemLp f 2 μ) (hy : MemLp y 2 μ)
    (hfn : 0≤ᵐ[μ] f) (hyn : 0≤ᵐ[μ] y) :
    (∫ k, f k*y k ∂μ) ≤ Real.sqrt (∫ k, (f k)^2 ∂μ) *
      Real.sqrt (∫ k, (y k)^2 ∂μ) := by
  have hc : Real.HolderConjugate 2 2 := by
    exact Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hy' : MemLp y (ENNReal.ofReal 2) μ := by simpa using hy
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc hfn hyn hf' hy'
  norm_num [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  simpa [Real.sqrt_eq_rpow] using h

/-- Cancellation is used at the actual vector-valued shell integral,
rather than only a pointwise statement. The remaining pointwise norm
defect controls the full signed shell including every cross term. -/
theorem actual_signed_shell_norm_bound {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure V) (hpres : MeasurePreserving (fun k : V => -k) μ μ)
    (hemb : MeasurableEmbedding (fun k : V => -k))
    (f : V → ℝ) (ψ : H) (y e : V → H) (R L : ℝ)
    (heven : ∀ k, f (-k)=f k)
    (hf : Integrable (fun k => if R<‖k‖ ∧ ‖k‖<L then ((f k)^2*‖ψ‖^2) • k else 0) μ)
    (ha : Integrable (fun k => if R<‖k‖ ∧ ‖k‖<L then ‖y k+f k • ψ+e k‖^2 • k else 0) μ)
    (hMajor : Integrable (fun k => if R<‖k‖ ∧ ‖k‖<L then
      ‖k‖*(2*(|f k| * ‖ψ‖)*(‖y k‖+‖e k‖)+2*(‖y k‖^2+‖e k‖^2)) else 0) μ) :
    ‖∫ k, (if R<‖k‖ ∧ ‖k‖<L then ‖y k+f k • ψ+e k‖^2 • k else 0) ∂μ‖ ≤
    ∫ k, (if R<‖k‖ ∧ ‖k‖<L then
      ‖k‖*(2*(|f k| * ‖ψ‖)*(‖y k‖+‖e k‖)+2*(‖y k‖^2+‖e k‖^2)) else 0) ∂μ := by
  let a : V → V := fun k => if R<‖k‖ ∧ ‖k‖<L then ‖y k+f k • ψ+e k‖^2 • k else 0
  let g : V → V := fun k => if R<‖k‖ ∧ ‖k‖<L then ((f k)^2*‖ψ‖^2) • k else 0
  let b : V → ℝ := fun k => if R<‖k‖ ∧ ‖k‖<L then
      ‖k‖*(2*(|f k| * ‖ψ‖)*(‖y k‖+‖e k‖)+2*(‖y k‖^2+‖e k‖^2)) else 0
  change ‖∫ k, a k ∂μ‖ ≤ ∫ k, b k ∂μ
  have hzero : (∫ k, g k ∂μ)=0 := actual_even_shell_cancellation μ hpres hemb f ‖ψ‖ R L heven
  have hid : (∫ k, a k ∂μ) = ∫ k, (a k-g k) ∂μ := by
    rw [integral_sub ha hf,hzero,sub_zero]
  rw [hid]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (ha.sub hf).norm hMajor
  filter_upwards [] with k
  change ‖a k-g k‖ ≤ b k
  by_cases hk : R<‖k‖ ∧ ‖k‖<L
  · simp only [a,g,b,if_pos hk]
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    have hsq : (f k)^2*‖ψ‖^2=(|f k| * ‖ψ‖)^2 := by
      rw [mul_pow,sq_abs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (actual_norm_square_defect ψ (y k) (e k) (f k)) (norm_nonneg k)
  · simp [a,g,b,hk]

#print axioms BosePolaronActual.actual_uv_radial_powers
#print axioms BosePolaronActual.actual_uv_cross_cauchy
#print axioms BosePolaronActual.actual_signed_shell_norm_bound
end BosePolaronActual

