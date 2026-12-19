import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped InnerProductSpace
noncomputable section
namespace RobinCapsule

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The reference cap mass and trace are read as L² norms. The seam
average is removed from the bulk and the curved trace in the same way. -/
def shiftedCapForm (ε β κ g : ℝ) (U : H) (trace : K) : ℝ :=
  g^2/ε + β*‖trace‖^2 - κ*‖U‖^2

theorem norm_extend_lower (x y : H) :
    ‖x‖^2-2*‖x‖*‖y‖ ≤ ‖x+y‖^2 := by
  rw [norm_add_sq_real]
  have h := real_inner_le_norm x (-y)
  rw [inner_neg_right,norm_neg] at h
  nlinarith [sq_nonneg ‖y‖]

theorem norm_extend_upper (x y : H) :
    ‖x+y‖^2≤‖x‖^2+2*‖x‖*‖y‖+‖y‖^2 := by
  rw [norm_add_sq_real]
  nlinarith [real_inner_le_norm x y]

theorem young_cap_bound {ε J m g : ℝ} (hε : 0<ε) :
    2*J*m*g ≤ 4*ε*J^2*m^2+g^2/(4*ε) := by
  have hh : 2*J*m*g - 4*ε*J^2*m^2 ≤ g^2/(4*ε) := by
    apply (le_div_iff₀ (by positivity : 0<4*ε)).2
    nlinarith [sq_nonneg (g-4*ε*J*m)]
  linarith

theorem shifted_cap_from_seam_poincare
    (ε β κ L g m : ℝ) (hε : 0<ε) (hβ : 0≤β) (hκ : 0≤κ) (hL : 0≤L) (hg : 0≤g)
    (hsmall : ε*κ*L^2 ≤ 1/4)
    (bulkUnit bulkError : H) (traceUnit traceError : K)
    (hbulk : ‖bulkError‖ ≤ L*g) (htrace : ‖traceError‖ ≤ L*g) :
    let J := (β*‖traceUnit‖ + κ*‖bulkUnit‖)*L
    (β*‖traceUnit‖^2-κ*‖bulkUnit‖^2-4*ε*J^2)*m^2 + g^2/(2*ε) ≤
      shiftedCapForm ε β κ g (m • bulkUnit+bulkError) (m • traceUnit+traceError) := by
  let J := (β*‖traceUnit‖ + κ*‖bulkUnit‖)*L
  have hb := norm_extend_upper (m • bulkUnit) bulkError
  have ht := norm_extend_lower (m • traceUnit) traceError
  simp only [norm_smul,Real.norm_eq_abs] at hb ht
  have hb' : ‖m • bulkUnit+bulkError‖^2 ≤
      m^2*‖bulkUnit‖^2+2*|m| *‖bulkUnit‖*(L*g)+(L*g)^2 := by
    refine hb.trans ?_
    rw [mul_pow,sq_abs]
    have he1 := mul_le_mul_of_nonneg_left hbulk (show 0≤2*|m| * ‖bulkUnit‖ by positivity)
    have he2 := pow_le_pow_left₀ (norm_nonneg _) hbulk 2
    linarith
  have ht' : m^2*‖traceUnit‖^2-2*|m| *‖traceUnit‖*(L*g) ≤
      ‖m • traceUnit+traceError‖^2 := by
    refine le_trans ?_ ht
    rw [mul_pow,sq_abs]
    have he1 := mul_le_mul_of_nonneg_left htrace (show 0≤2*|m| * ‖traceUnit‖ by positivity)
    linarith
  have hsub := sub_le_sub (mul_le_mul_of_nonneg_left ht' hβ)
    (mul_le_mul_of_nonneg_left hb' hκ)
  have hYoung := young_cap_bound (J := J) (m := |m|) (g := g) hε
  rw [sq_abs] at hYoung
  have hErr : κ*(L*g)^2 ≤ g^2/(4*ε) := by
    apply (le_div_iff₀ (by positivity : 0<4*ε)).2
    have h := mul_le_mul_of_nonneg_right hsmall (sq_nonneg g)
    nlinarith
  change (β*‖traceUnit‖^2-κ*‖bulkUnit‖^2-4*ε*J^2)*m^2+g^2/(2*ε) ≤ _
  unfold shiftedCapForm
  have hhalf : g^2/(2*ε)+g^2/(4*ε)+g^2/(4*ε)=g^2/ε := by field_simp; ring
  dsimp [J] at hYoung ⊢
  nlinarith [hsub,hYoung,hErr,hhalf]

#print axioms shifted_cap_from_seam_poincare
end RobinCapsule
