import ASEPActualPalmMarkedCountUpdates
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmMarkedArrowSum (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable) (u:ActualPalmMarkedState):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmMarkedArrowUpdate (i,some x) u))+F (actualPalmMarkedArrowUpdate (i,none) u))

def actualPalmMarkedFiniteGenerator (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmMarkedObservable):ActualPalmMarkedObservable:=
  fun η=>actualPalmMarkedArrowSum p S F η-(actualPalmFiniteArrowRate p S:ℂ)*F η

theorem actualPalmMarkedFiniteGeneratorBranches (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F):
    actualPalmMarkedFiniteGenerator p S F=
      fun η=>∑i:Fin 4,(p i:ℂ)*
       ((∑x∈(S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))),
         (actualPalmMarkedBranch (i,some x) true F η-actualPalmMarkedBranch (i,some x) false F η))+
        (actualPalmMarkedBranch (i,none) true F η-actualPalmMarkedBranch (i,none) false F η)):=by
  funext η
  unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum actualPalmFiniteArrowRate
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [←actualPalmMarkedBranchDifference]
  have he:(∑x∈S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),
      (F (actualPalmMarkedArrowUpdate (i,some x) η)-F η))=
      ∑x∈S i,(F (actualPalmMarkedArrowUpdate (i,some x) η)-F η):=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact actualPalmMarkedBulkOutsideSupport V F hF i x (fun hh=>hn (Finset.mem_inter.mpr ⟨hx,hh⟩)) η
  rw [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

def actualPalmMarkedGeneratorLinear (p:Fin 4→ℝ) (S:Fin 4→Finset Site):Module.End ℂ ActualPalmMarkedObservable where
  toFun:=actualPalmMarkedFiniteGenerator p S
  map_add':=by
    intro F G
    funext η
    unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum
    simp_rw [Pi.add_apply,Finset.sum_add_distrib]
    have he:(∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmMarkedArrowUpdate (i,some x) η))+
      (∑x∈S i,G (actualPalmMarkedArrowUpdate (i,some x) η))+
      (F (actualPalmMarkedArrowUpdate (i,none) η)+G (actualPalmMarkedArrowUpdate (i,none) η))))=
      (∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmMarkedArrowUpdate (i,some x) η))+F (actualPalmMarkedArrowUpdate (i,none) η)))+
      (∑i:Fin 4,(p i:ℂ)*((∑x∈S i,G (actualPalmMarkedArrowUpdate (i,some x) η))+G (actualPalmMarkedArrowUpdate (i,none) η))) :=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he];ring
  map_smul':=by
    intro c F
    funext η
    unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
    rw [←Finset.mul_sum]
    ring

theorem actualPalmMarkedGeneratorLinearBranches (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F):
    actualPalmMarkedGeneratorLinear p S F=
      ∑i:Fin 4,(p i:ℂ) •
        ((∑x∈(S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))),
          (actualPalmMarkedBranch (i,some x) true F-actualPalmMarkedBranch (i,some x) false F))+
          (actualPalmMarkedBranch (i,none) true F-actualPalmMarkedBranch (i,none) false F)):=by
  funext η
  change actualPalmMarkedFiniteGenerator p S F η=_
  rw [actualPalmMarkedFiniteGeneratorBranches p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]

#print axioms actualPalmMarkedFiniteGeneratorBranches
#print axioms actualPalmMarkedGeneratorLinear
#print axioms actualPalmMarkedGeneratorLinearBranches
end
end ASEPTwoPin
