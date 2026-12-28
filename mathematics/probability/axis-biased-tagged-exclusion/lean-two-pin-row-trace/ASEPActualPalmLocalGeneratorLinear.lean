import ASEPActualPalmLocalArrowGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmLocalGeneratorLinear (p:Fin 4→ℝ) (S:Fin 4→Finset Site):Module.End ℂ ActualPalmObservable where
  toFun:=actualPalmFiniteLocalGenerator p S
  map_add':=by
    intro F G
    funext η
    unfold actualPalmFiniteLocalGenerator actualPalmFiniteArrowSum
    simp_rw [Pi.add_apply,Finset.sum_add_distrib]
    have he:(∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmArrowUpdate (i,some x) η))+
      (∑x∈S i,G (actualPalmArrowUpdate (i,some x) η))+
      (F (actualPalmArrowUpdate (i,none) η)+G (actualPalmArrowUpdate (i,none) η))))=
      (∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmArrowUpdate (i,some x) η))+F (actualPalmArrowUpdate (i,none) η)))+
      (∑i:Fin 4,(p i:ℂ)*((∑x∈S i,G (actualPalmArrowUpdate (i,some x) η))+G (actualPalmArrowUpdate (i,none) η))) :=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he];ring
  map_smul':=by
    intro c F
    funext η
    unfold actualPalmFiniteLocalGenerator actualPalmFiniteArrowSum
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
    rw [←Finset.mul_sum]
    ring

theorem actualPalmLocalGeneratorLinearBranches (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F):
    actualPalmLocalGeneratorLinear p S F=
      ∑i:Fin 4,(p i:ℂ) •
        ((∑x∈(S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))),
          (actualPalmArrowBranch (i,some x) true F-actualPalmArrowBranch (i,some x) false F))+
          (actualPalmArrowBranch (i,none) true F-actualPalmArrowBranch (i,none) false F)):=by
  funext η
  change actualPalmFiniteLocalGenerator p S F η=_
  rw [actualPalmFiniteLocalGeneratorBranches p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]

#print axioms actualPalmLocalGeneratorLinear
#print axioms actualPalmLocalGeneratorLinearBranches
end
end ASEPTwoPin
