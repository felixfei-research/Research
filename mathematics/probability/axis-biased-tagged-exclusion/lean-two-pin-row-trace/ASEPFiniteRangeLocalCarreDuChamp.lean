import ASEPFiniteRangeGraphAdjointEquality
import ASEPActualPalmLocalCarreDuChamp
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeFiniteLocalGeneratorIncrements (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (η:Site→Bool):
    asepFiniteRangeFiniteLocalGenerator D p S F η=
      ∑i∈D,(p i:ℂ)*((Finset.sum (S i) (fun x=>F (asepFiniteRangeArrowUpdate (i,some x) η)-F η))+
      (F (asepFiniteRangeArrowUpdate (i,none) η)-F η)):=by
  unfold asepFiniteRangeFiniteLocalGenerator asepFiniteRangeFiniteArrowSum asepFiniteRangeFiniteArrowRate
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem asepFiniteRangeFiniteLocalCarreDuChamp (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (η:Site→Bool):
    (asepFiniteRangeFiniteLocalGenerator D p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-
      2*(star (F η)*asepFiniteRangeFiniteLocalGenerator D p S F η).re=
      ∑i∈D,p i*((∑x∈S i,‖F (asepFiniteRangeArrowUpdate (i,some x) η)-F η‖^2)+
      ‖F (asepFiniteRangeArrowUpdate (i,none) η)-F η‖^2):=by
  rw [asepFiniteRangeFiniteLocalGeneratorIncrements,asepFiniteRangeFiniteLocalGeneratorIncrements]
  simp only [Finset.mul_sum,Complex.re_sum]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (star (F η)) (p i:ℂ)]
  simp only [Complex.re_ofReal_mul,mul_add,Complex.add_re,Finset.mul_sum,
    Complex.re_sum,Complex.sub_re,Complex.ofReal_re]
  have he:∀z:ℂ,‖z‖^2-‖F η‖^2-2*(star (F η)*(z-F η)).re=‖z-F η‖^2:=by
    intro z
    linarith [actualJumpNormSquaredIdentity (F η) z]
  have hsum: (∑x∈S i,(‖F (asepFiniteRangeArrowUpdate (i,some x) η)‖^2-‖F η‖^2))-
      2*(∑x∈S i,(star (F η)*(F (asepFiniteRangeArrowUpdate (i,some x) η)-F η)).re)=
      ∑x∈S i,‖F (asepFiniteRangeArrowUpdate (i,some x) η)-F η‖^2:=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact he _
  simp_rw [←Finset.mul_sum]
  linear_combination (p i)*hsum+(p i)*he (F (asepFiniteRangeArrowUpdate (i,none) η))

#print axioms asepFiniteRangeFiniteLocalCarreDuChamp
end
end ASEPTwoPin
