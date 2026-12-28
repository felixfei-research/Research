import ASEPActualPalmGraphicalMarkUpdate
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmFiniteArrowRate (p:Fin 4→ℝ) (S:Fin 4→Finset Site):ℝ:=
  ∑i:Fin 4,p i*((S i).card+1:ℕ)

def actualPalmFiniteArrowSum (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (η:Site→Bool):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*((∑x∈S i,F (actualPalmArrowUpdate (i,some x) η))+F (actualPalmArrowUpdate (i,none) η))

theorem actualPalmFiniteArrowGeneratorExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (S:Fin 4→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    actualPalmFiniteArrowSum p S F η-(actualPalmFiniteArrowRate p S:ℂ)*F η=
      actualPalmPhysicalCylinderGenerator ρ s p V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  unfold actualPalmFiniteArrowSum actualPalmFiniteArrowRate actualPalmPhysicalCylinderGenerator
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPalmPhysicalDirectionGenerator,tsum_eq_sum (s:=S i)
    (fun x hx=>actualPalmBulkPhysicalIncrementOutside ρ hρ hρ1 V _ x g hG η (fun he=>hx (hS i he)))]
  simp_rw [←actualPalmArrowBulkUpdateIncrement,←actualPalmArrowTagUpdateIncrement]
  change (p i:ℂ)*((∑x∈S i,F (actualPalmArrowUpdate (i,some x) η))+F (actualPalmArrowUpdate (i,none) η))-
    (p i:ℂ)*(((S i).card:ℂ)+1)*F η=
    (p i:ℂ)*((∑x∈S i,(F (actualPalmArrowUpdate (i,some x) η)-F η))+
      (F (actualPalmArrowUpdate (i,none) η)-F η))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem actualPalmFiniteArrowSumBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:(Site→Bool)→ℂ) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:Site→Bool):
    ‖actualPalmFiniteArrowSum p S F η‖≤actualPalmFiniteArrowRate p S*M:=by
  unfold actualPalmFiniteArrowSum actualPalmFiniteArrowRate
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  calc
    _≤p i*(‖∑x∈S i,F (actualPalmArrowUpdate (i,some x) η)‖+‖F (actualPalmArrowUpdate (i,none) η)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp i)
    _≤p i*((∑x∈S i,‖F (actualPalmArrowUpdate (i,some x) η)‖)+M):=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) (hM _)) (hp i)
    _≤p i*((∑x∈S i,M)+M):=mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun x hx=>hM _)) _) (hp i)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring

#print axioms actualPalmFiniteArrowGeneratorExact
#print axioms actualPalmFiniteArrowSumBound
end
end ASEPTwoPin
