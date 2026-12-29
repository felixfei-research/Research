import ASEPFiniteRangeMarkedLocalGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedLocalGeneratorLinear (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):Module.End ℂ (ASEPFiniteRangeMarkedObservable D) where
  toFun:=asepFiniteRangeMarkedLocalGenerator D p S
  map_add':=by
    intro F G
    funext η
    unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
    simp_rw [Pi.add_apply,Finset.sum_add_distrib]
    have he:(∑i∈D,(p i:ℂ)*((∑x∈S i,F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η))+
      (∑x∈S i,G (asepFiniteRangeMarkedArrowUpdate D (i,some x) η))+
      (F (asepFiniteRangeMarkedArrowUpdate D (i,none) η)+G (asepFiniteRangeMarkedArrowUpdate D (i,none) η))))=
      (∑i∈D,(p i:ℂ)*((∑x∈S i,F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η))+F (asepFiniteRangeMarkedArrowUpdate D (i,none) η)))+
      (∑i∈D,(p i:ℂ)*((∑x∈S i,G (asepFiniteRangeMarkedArrowUpdate D (i,some x) η))+G (asepFiniteRangeMarkedArrowUpdate D (i,none) η))) :=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he];ring
  map_smul':=by
    intro c F
    funext η
    unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [←Finset.mul_sum,←mul_add,mul_left_comm (p _:ℂ) c]
    rw [←Finset.mul_sum]
    ring

theorem asepFiniteRangeMarkedLocalGeneratorLinearBranches (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S F=
      ∑i∈D,(p i:ℂ) •
        ((∑x∈(S i∩actualPalmBulkAffectedSites V i),
          (asepFiniteRangeMarkedBranch D (i,some x) true F-asepFiniteRangeMarkedBranch D (i,some x) false F))+
          (asepFiniteRangeMarkedBranch D (i,none) true F-asepFiniteRangeMarkedBranch D (i,none) false F)):=by
  funext η
  change asepFiniteRangeMarkedLocalGenerator D p S F η=_
  rw [asepFiniteRangeMarkedLocalGeneratorBranches D p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]

#print axioms asepFiniteRangeMarkedLocalGeneratorLinear
#print axioms asepFiniteRangeMarkedLocalGeneratorLinearBranches
end
end ASEPTwoPin
