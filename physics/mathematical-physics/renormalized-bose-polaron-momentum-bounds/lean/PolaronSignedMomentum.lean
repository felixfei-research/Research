import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory
namespace BosePolaronActual

/-- Exact cancellation of the even radial leading UV term on every
symmetric shell, in the vector-valued Bochner integral itself. -/
theorem actual_even_shell_cancellation {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) (hpres : MeasurePreserving (fun k : V => -k) μ μ)
    (hemb : MeasurableEmbedding (fun k : V => -k))
    (f : V → ℝ) (a R L : ℝ) (heven : ∀ k, f (-k)=f k) :
    (∫ k, (if R<‖k‖ ∧ ‖k‖<L then ((f k)^2*a^2) • k else 0) ∂μ) = 0 := by
  let G : V → V := fun k => if R<‖k‖ ∧ ‖k‖<L then ((f k)^2*a^2) • k else 0
  have hG : ∀ k : V, G (-k) = -G k := by
    intro k
    simp only [G,norm_neg,heven]
    split <;> simp
  have h := hpres.integral_comp hemb G
  have heq : (fun k => G (-k)) = fun k => -G k := funext hG
  rw [heq,integral_neg] at h
  change (∫ k, G k ∂μ) = 0
  have he : (2:ℝ) • (∫ k, G k ∂μ) = 0 := by
    rw [two_smul]
    calc
      _ = -(∫ k, G k ∂μ)+(∫ k, G k ∂μ) := congrArg (fun x => x+(∫ k, G k ∂μ)) h.symm
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- The genuine norm-square defect of the dressed free annihilator after
the leading profile is removed. No cross term is discarded. -/
theorem actual_norm_square_defect {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ψ y e : H) (f : ℝ) :
    |‖y+f • ψ+e‖^2-(|f| * ‖ψ‖)^2| ≤
      2*(|f| * ‖ψ‖)*(‖y‖+‖e‖)+2*(‖y‖^2+‖e‖^2) := by
  let A := y+f • ψ+e
  let B := f • ψ
  let M := ‖y‖+‖e‖
  have hb : ‖B‖=|f| * ‖ψ‖ := by dsimp [B]; rw [norm_smul,Real.norm_eq_abs]
  have hdiff : ‖A-B‖ ≤ M := by
    have heq : A-B=y+e := by dsimp [A,B]; abel
    rw [heq]
    exact norm_add_le _ _
  have hA : ‖A‖ ≤ ‖B‖+M := by
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel] at h
    linarith
  have hB : ‖B‖ ≤ ‖A‖+M := by
    have h := norm_add_le (B-A) A
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith
  have habs : |‖A‖-‖B‖|≤M := abs_le.mpr ⟨by linarith,by linarith⟩
  have hfactor : ‖A‖^2-‖B‖^2=(‖A‖-‖B‖)*(‖A‖+‖B‖) := by ring
  have hnon : 0≤‖A‖+‖B‖ := by positivity
  have hm : 0≤M := by dsimp [M]; positivity
  have hmul := mul_le_mul_of_nonneg_right habs hnon
  have hmul2 := mul_le_mul_of_nonneg_left (show ‖A‖+‖B‖≤2*‖B‖+M by linarith) hm
  have ht : M^2 ≤ 2*(‖y‖^2+‖e‖^2) := by dsimp [M]; nlinarith [sq_nonneg (‖y‖-‖e‖)]
  change |‖A‖^2-(|f| * ‖ψ‖)^2|≤_
  rw [← hb,hfactor,abs_mul,abs_of_nonneg hnon]
  change _≤2*‖B‖*M+2*(‖y‖^2+‖e‖^2)
  nlinarith

/-- Two-sided variational and acoustic comparison for every real perturbation
gives the actual signed-momentum velocity bound without differentiability. -/
theorem actual_signed_velocity (c v : ℝ) (hc : 0≤c)
    (h : ∀ δ : ℝ, -c*|δ|≤δ*v+δ^2/2) :
    |v|≤c := by
  apply abs_le.mpr
  constructor
  · by_contra! hn
    have ht := h (-c-v)
    rw [abs_of_pos (by linarith : 0 < -c-v)] at ht
    nlinarith [sq_pos_of_ne_zero (show -c-v≠0 by linarith)]
  · by_contra! hn
    have ht := h (c-v)
    rw [abs_of_neg (by linarith : c-v<0)] at ht
    nlinarith [sq_pos_of_ne_zero (show c-v≠0 by linarith)]

/-- The actual Eq.(signedtail) and Eq.(IR) inequality forbids unbounded
total momentum. This chooses an explicit loose bound, not an optimized
critical radius. Powers are the physical s=1/8. -/
theorem actual_finite_radius (p c C CR R : ℝ)
    (hp : 0≤p) (hc : 0≤c) (hC : 0≤C) (hCR : 0≤CR)
    (hR : 1≤R) (hR4 : 4*C<R)
    (hbound : p-c ≤ CR+C*((1+p)/R + Real.sqrt ((1+p)/R) +
       (1+p)^((1/4):ℝ)/R^((1/2):ℝ) +
       (1+p)^((1/8):ℝ)/R^((1/4):ℝ))) :
    p ≤ 2*(c+CR+9*C*(C+1))+1 := by
  let z := Real.sqrt (1+p)
  have hz : 0≤z := Real.sqrt_nonneg _
  have hz2 : z^2=1+p := Real.sq_sqrt (by linarith)
  have hRp : 0<R := by linarith
  have hp1 : 1≤1+p := by linarith
  have hfrac : (1+p)/R≤1+p := by
    apply (div_le_iff₀ hRp).2
    nlinarith
  have hsqrt : Real.sqrt ((1+p)/R) ≤ z := Real.sqrt_le_sqrt hfrac
  have hpow1 : (1+p)^((1/4):ℝ) ≤ z := by
    dsimp [z]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hpow2 : (1+p)^((1/8):ℝ) ≤ z := by
    dsimp [z]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hR1 : 1≤R^((1/2):ℝ) := Real.one_le_rpow hR (by norm_num)
  have hR2 : 1≤R^((1/4):ℝ) := Real.one_le_rpow hR (by norm_num)
  have hpow1' : (1+p)^((1/4):ℝ)/R^((1/2):ℝ)≤z := by
    apply (div_le_iff₀ (by linarith : 0<R^((1/2):ℝ))).2
    nlinarith
  have hpow2' : (1+p)^((1/8):ℝ)/R^((1/4):ℝ)≤z := by
    apply (div_le_iff₀ (by linarith : 0<R^((1/4):ℝ))).2
    nlinarith
  have ht : C*((1+p)/R+Real.sqrt ((1+p)/R)+(1+p)^((1/4):ℝ)/R^((1/2):ℝ)+(1+p)^((1/8):ℝ)/R^((1/4):ℝ))
      ≤ C*((1+p)/R+3*z) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hsmall : C*((1+p)/R)≤(1+p)/4 := by
    have hprod := mul_le_mul_of_nonneg_right (show C≤R/4 by linarith) (show 0≤(1+p)/R by positivity)
    have heq : R/4*((1+p)/R)=(1+p)/4 := by field_simp
    rwa [heq] at hprod
  have hy : 3*C*z≤(1+p)/4+9*C*(C+1) := by
    nlinarith [sq_nonneg (z/2-3*C)]
  nlinarith

#print axioms BosePolaronActual.actual_even_shell_cancellation
#print axioms BosePolaronActual.actual_norm_square_defect
#print axioms BosePolaronActual.actual_signed_velocity
#print axioms BosePolaronActual.actual_finite_radius
end BosePolaronActual

