import ASEPFiniteRangeHilbertSemigroup
import ASEPActualPalmNormalizedArrowStep
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeFiniteArrowStep (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (η:Site→Bool):ℂ:=
  (asepFiniteRangeFiniteArrowRate D p S:ℂ)⁻¹*asepFiniteRangeFiniteArrowSum D p S F η

theorem asepFiniteRangeFiniteArrowStepSub (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F G:(Site→Bool)→ℂ):
    asepFiniteRangeFiniteArrowStep D p S (F-G)=asepFiniteRangeFiniteArrowStep D p S F-asepFiniteRangeFiniteArrowStep D p S G:=by
  funext η
  unfold asepFiniteRangeFiniteArrowStep asepFiniteRangeFiniteArrowSum
  simp_rw [Pi.sub_apply,Finset.sum_sub_distrib]
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem asepFiniteRangeFiniteArrowStepScale (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (c:ℂ):
    asepFiniteRangeFiniteArrowStep D p S (fun η=>c*F η)=fun η=>c*asepFiniteRangeFiniteArrowStep D p S F η:=by
  funext η
  unfold asepFiniteRangeFiniteArrowStep asepFiniteRangeFiniteArrowSum
  simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
  rw [←Finset.mul_sum]
  ring

theorem asepFiniteRangeFiniteArrowStepContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:Site→Bool):
    ‖asepFiniteRangeFiniteArrowStep D p S F η‖≤M:=by
  unfold asepFiniteRangeFiniteArrowStep
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left (asepFiniteRangeFiniteArrowSumBound D p hp S F M hM η) (inv_nonneg.mpr hR.le)).trans_eq
    (by field_simp)

#print axioms asepFiniteRangeFiniteArrowStepSub
#print axioms asepFiniteRangeFiniteArrowStepScale
#print axioms asepFiniteRangeFiniteArrowStepContract
end
end ASEPTwoPin
