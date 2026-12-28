import ASEPActualPalmFinitePoissonDerivative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmFiniteArrowStep (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (η:Site→Bool):ℂ:=
  (actualPalmFiniteArrowRate p S:ℂ)⁻¹*actualPalmFiniteArrowSum p S F η

theorem actualPalmFiniteArrowStepSub (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F G:(Site→Bool)→ℂ):
    actualPalmFiniteArrowStep p S (F-G)=actualPalmFiniteArrowStep p S F-actualPalmFiniteArrowStep p S G:=by
  funext η
  unfold actualPalmFiniteArrowStep actualPalmFiniteArrowSum
  simp_rw [Pi.sub_apply,Finset.sum_sub_distrib]
  rw [←mul_sub,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualPalmFiniteArrowStepScale (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (c:ℂ):
    actualPalmFiniteArrowStep p S (fun η=>c*F η)=fun η=>c*actualPalmFiniteArrowStep p S F η:=by
  funext η
  unfold actualPalmFiniteArrowStep actualPalmFiniteArrowSum
  simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
  rw [←Finset.mul_sum]
  ring

theorem actualPalmFiniteArrowStepContract (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (hR:0<actualPalmFiniteArrowRate p S)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:Site→Bool):
    ‖actualPalmFiniteArrowStep p S F η‖≤M:=by
  unfold actualPalmFiniteArrowStep
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact (mul_le_mul_of_nonneg_left (actualPalmFiniteArrowSumBound p hp S F M hM η) (inv_nonneg.mpr hR.le)).trans_eq
    (by field_simp)

#print axioms actualPalmFiniteArrowStepSub
#print axioms actualPalmFiniteArrowStepScale
#print axioms actualPalmFiniteArrowStepContract
end
end ASEPTwoPin
