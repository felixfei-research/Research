import ASEPFiniteRangeLocalArrowGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeLocalGeneratorLinear (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):Module.End ℂ ActualPalmObservable where
  toFun:=asepFiniteRangeFiniteLocalGenerator D p S
  map_add':=by
    intro F G
    funext η
    unfold asepFiniteRangeFiniteLocalGenerator asepFiniteRangeFiniteArrowSum
    simp_rw [Pi.add_apply,Finset.sum_add_distrib]
    have he:(∑i∈D,(p i:ℂ)*((∑x∈S i,F (asepFiniteRangeArrowUpdate (i,some x) η))+
      (∑x∈S i,G (asepFiniteRangeArrowUpdate (i,some x) η))+
      (F (asepFiniteRangeArrowUpdate (i,none) η)+G (asepFiniteRangeArrowUpdate (i,none) η))))=
      (∑i∈D,(p i:ℂ)*((∑x∈S i,F (asepFiniteRangeArrowUpdate (i,some x) η))+F (asepFiniteRangeArrowUpdate (i,none) η)))+
      (∑i∈D,(p i:ℂ)*((∑x∈S i,G (asepFiniteRangeArrowUpdate (i,some x) η))+G (asepFiniteRangeArrowUpdate (i,none) η))) :=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he];ring
  map_smul':=by
    intro c F
    funext η
    unfold asepFiniteRangeFiniteLocalGenerator asepFiniteRangeFiniteArrowSum
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
    rw [←Finset.mul_sum]
    ring

theorem asepFiniteRangeLocalGeneratorLinearBranches (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F):
    asepFiniteRangeLocalGeneratorLinear D p S F=
      ∑i∈D,(p i:ℂ) •
        ((∑x∈(S i∩actualPalmBulkAffectedSites V i),
          (asepFiniteRangeArrowBranch (i,some x) true F-asepFiniteRangeArrowBranch (i,some x) false F))+
          (asepFiniteRangeArrowBranch (i,none) true F-asepFiniteRangeArrowBranch (i,none) false F)):=by
  funext η
  change asepFiniteRangeFiniteLocalGenerator D p S F η=_
  rw [asepFiniteRangeFiniteLocalGeneratorBranches D p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]

#print axioms asepFiniteRangeLocalGeneratorLinear
#print axioms asepFiniteRangeLocalGeneratorLinearBranches
end
end ASEPTwoPin
