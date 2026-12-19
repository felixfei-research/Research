import GinibreEdgeCriticalTailDuhamel
import GinibreEdgeCriticalTailIntegrated

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2700000

def edgeCriticalErrorDiag (n : ℕ) (v : ℝ) : ℝ :=
  ‖edgeRaise n (edgeRawEval n v)-Real.sqrt 2 • edgeRawEval n v‖^2

def edgeCriticalTailC : ℝ := 2*(bulkPositiveBound (Real.sqrt 2) 2)⁻¹

theorem edgeKernel_diag_critical (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) :
    (edgeKernelFinite n (Real.sqrt 2) u v u v).re ≤
      edgeCriticalTailC * Real.exp (-2*Real.sqrt 2*u) * (edgeProjectionKernel n v v).re +
      (edgeCriticalTailC/(Real.sqrt 2)^2) * Real.exp (-u^2/bulkN n) * edgeCriticalErrorDiag n v := by
  let a := Real.sqrt 2
  let r := edgeRawEval n v
  let E := edgeTranslationStar n u r
  let c := bulkPositiveBound a 2
  let d := ‖edgeRaise n r-a • r‖
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := Real.exp_pos _
  have hInv := bulkCoercive_inverse_bound (edgeGram n a) c hc (edgeGram_coercive_all n a) E
  have hRe := (Complex.re_le_norm ⟪E,Ring.inverse (edgeGram n a) E⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hq := edgeCritical_translationStar_duhamel n u hu r
  have hp : ‖edgeCriticalPhaseStar u‖ = 1 := by
    unfold edgeCriticalPhaseStar
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hT : Real.exp (-a*u)*‖E‖ ≤ a⁻¹*d + Real.exp (-a*u)*‖r‖ := by
    let p := edgeCriticalPhaseStar u • r
    have ht' : ‖E‖ ≤ ‖E-p‖+‖p‖ := by
      conv_lhs => rw [← sub_add_cancel E p]
      exact norm_add_le _ _
    have hb := mul_le_mul_of_nonneg_left ht' (Real.exp_pos (-a*u)).le
    change (Real.exp (-a*u))*‖E‖ ≤ _ at hb
    unfold p at hb
    rw [mul_add,norm_smul,hp,one_mul] at hb
    exact hb.trans (add_le_add_right hq _)
  have hTs : (Real.exp (-a*u)*‖E‖)^2 ≤ 2*((a⁻¹*d)^2+(Real.exp (-a*u)*‖r‖)^2) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (-a*u)*‖E‖) hT 2
    exact h.trans (by nlinarith [sq_nonneg (a⁻¹*d-Real.exp (-a*u)*‖r‖)])
  have hF : bulkFactor n a u = Real.exp (-u^2/(2*bulkN n))*Real.exp (-a*u) := by
    unfold bulkFactor
    rw [← Real.exp_add]
    congr 1
    ring
  have hExp : (Real.exp (-u^2/(2*bulkN n)))^2 = Real.exp (-u^2/bulkN n) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he2 : (Real.exp (-a*u))^2 = Real.exp (-2*a*u) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hGauss : Real.exp (-u^2/bulkN n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (bulkN_pos n).le)
  change (((bulkFactor n a u * bulkFactor n a u : ℝ):ℂ) *
    ⟪E,Ring.inverse (edgeGram n a) E⟫_ℂ).re ≤ _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,edgeRawEval_diag]
  calc
    _ ≤ (bulkFactor n a u)^2 * (‖E‖*(c⁻¹*‖E‖)) := by
      rw [←pow_two (bulkFactor n a u)]
      exact mul_le_mul_of_nonneg_left (hRe.trans (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))) (sq_nonneg _)
    _ = c⁻¹*Real.exp (-u^2/bulkN n)*(Real.exp (-a*u)*‖E‖)^2 := by
      rw [hF,mul_pow,hExp]
      ring
    _ ≤ c⁻¹*Real.exp (-u^2/bulkN n)*(2*((a⁻¹*d)^2+(Real.exp (-a*u)*‖r‖)^2)) :=
      mul_le_mul_of_nonneg_left hTs (by positivity)
    _ = (2*c⁻¹/(a^2))*Real.exp (-u^2/bulkN n)*d^2 +
        Real.exp (-u^2/bulkN n)*((2*c⁻¹)*Real.exp (-2*a*u)*‖r‖^2) := by
      simp only [mul_pow,he2,inv_pow,div_eq_mul_inv]
      ring
    _ ≤ _ := by
      rw [show edgeCriticalTailC = 2*c⁻¹ from rfl,show edgeCriticalErrorDiag n v = d^2 from rfl]
      have hm := mul_le_of_le_one_left (by positivity :
        0 ≤ (2*c⁻¹)*Real.exp (-2*a*u)*‖r‖^2) hGauss
      change _ ≤ (2*c⁻¹)*Real.exp (-2*a*u)*‖r‖^2 +
        (2*c⁻¹/a^2)*Real.exp (-u^2/bulkN n)*d^2
      linarith

#print axioms edgeKernel_diag_critical
end
end GinibreWall
