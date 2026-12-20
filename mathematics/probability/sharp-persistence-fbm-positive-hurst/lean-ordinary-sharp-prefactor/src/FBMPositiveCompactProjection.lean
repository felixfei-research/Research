import FBMPositiveCompactConvergence
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
The rank-one real operator-norm limit in ordinary fBM §5 from the
strictly decreasing weighted norm on the exact left-mean-zero space.
-/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace PositiveHurstFBM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => (E →L[ℝ] E)

def positiveModeProjection (φ : E →L[ℝ] ℝ) (ψ : E) : End := φ.smulRight ψ

theorem positiveModeProjection_apply (φ : E →L[ℝ] ℝ) (ψ x : E) :
    positiveModeProjection φ ψ x = φ x • ψ := rfl

theorem compactPowers_to_positiveModeProjection
    (S : End) (φ : E →L[ℝ] ℝ) (ψ : E)
    (hNorm : φ ψ = 1) (hRight : S ψ = ψ)
    (hVanish : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : E,
      φ x = 0 → ‖x‖ ≤ 1 → ‖(S^n) x‖ < ε) :
    Tendsto (fun n : ℕ ↦ (S^n : End)) atTop (𝓝 (positiveModeProjection φ ψ)) := by
  let P := positiveModeProjection φ ψ
  let Q : End := 1-P
  have hQ (x : E) : φ (Q x) = 0 := by
    change φ (x-φ x • ψ) = 0
    rw [map_sub,map_smul,hNorm,smul_eq_mul,mul_one,sub_self]
  have hFix (n : ℕ) : (S^n) ψ = ψ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,hRight]
  have hDiff (n : ℕ) (x : E) : (((S^n : End)-P) x) = (S^n) (Q x) := by
    change (S^n) x-φ x • ψ = (S^n) (x-φ x • ψ)
    rw [map_sub,map_smul,hFix]
  apply Metric.tendsto_atTop.2
  intro ε hε
  let d : ℝ := ε/(2*(‖Q‖+1))
  have hd : 0 < d := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := hVanish d hd
  refine ⟨N,fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  change ‖(S^n : End)-P‖ < ε
  have hScale (x : E) (hx : φ x = 0) : ‖(S^n) x‖ ≤ d*‖x‖ := by
    by_cases hx₀ : x = 0
    · simp [hx₀]
    let y := (‖x‖)⁻¹ • x
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnx.le),inv_mul_cancel₀ hnx.ne']
    have hyφ : φ y = 0 := by dsimp [y]; rw [map_smul,hx,smul_zero]
    have hxy : ‖x‖ • y = x := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hnx.ne',one_smul]
    have hMap := congrArg (fun z : E ↦ ‖(S^n) z‖) hxy
    change ‖(S^n) (‖x‖ • y)‖ = ‖(S^n) x‖ at hMap
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnx.le] at hMap
    rw [← hMap,mul_comm d]
    exact mul_le_mul_of_nonneg_left (hN n hn y hyφ hy.le).le hnx.le
  have bound : ‖(S^n : End)-P‖ ≤ d*‖Q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd.le (norm_nonneg Q))
    intro x
    calc
      ‖((S^n : End)-P) x‖ = ‖(S^n) (Q x)‖ := congrArg norm (hDiff n x)
      _ ≤ d*‖Q x‖ := hScale _ (hQ x)
      _ ≤ (d*‖Q‖)*‖x‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Q.le_opNorm x) hd.le
  apply bound.trans_lt
  have hdEq : d*(2*(‖Q‖+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg hd.le (norm_nonneg Q)]

theorem positiveCompact_right_fixed_span (S : End) (φ : E →L[ℝ] ℝ)
    (ψ : E) (hLim : Tendsto (fun n : ℕ ↦ (S^n : End)) atTop (𝓝 (positiveModeProjection φ ψ)))
    {x : E} (hx : S x = x) :
    x = φ x • ψ := by
  have hPow (n : ℕ) : (S^n) x = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,hx]
  let J : End →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have hEval : Tendsto (fun n : ℕ ↦ (S^n) x) atTop (𝓝 (φ x • ψ)) := by
    have hJ := J.continuous.continuousAt.tendsto.comp hLim
    simpa only [J,Function.comp_apply,ContinuousLinearMap.apply_apply,positiveModeProjection_apply] using hJ
  have hConst : Tendsto (fun n : ℕ ↦ (S^n) x) atTop (𝓝 x) := by
    rw [show (fun n : ℕ ↦ (S^n) x) = (fun _ : ℕ ↦ x) from funext hPow]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hConst hEval

#print axioms compactPowers_to_positiveModeProjection
#print axioms positiveCompact_right_fixed_span

end PositiveHurstFBM
