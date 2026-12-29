import ASEPFiniteRangeLocalArrowBranches
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangeFiniteArrowRate (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site):ℝ:=
  ∑z∈D,p z*((S z).card+1:ℕ)

def asepFiniteRangeFiniteArrowSum (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable) (η:Site→Bool):ℂ:=
  ∑z∈D,(p z:ℂ)*((∑x∈S z,F (asepFiniteRangeArrowUpdate (z,some x) η))+F (asepFiniteRangeArrowUpdate (z,none) η))

theorem asepFiniteRangeArrowBulkUpdateIncrement (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (η:Site→Bool) (z x:Site):
    actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (z,some x) η)-actualCylinderEval ρ s V g η=
      actualPalmBulkPhysicalSiteIncrement ρ s V z x g η:=by
  unfold asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation actualPalmBulkGate actualPalmBulkPhysicalSiteIncrement
  dsimp only
  by_cases hx:x=0∨x= -z
  · simp [hx]
  · simp only [if_neg hx]
    cases h1:η (squeezeSite x) <;> cases h2:η (squeezeSite (x+z)) <;> simp [h1,h2,actualBulkOccupancy]

theorem asepFiniteRangeArrowTagUpdateIncrement (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (η:Site→Bool) (z:Site):
    actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (z,none) η)-actualCylinderEval ρ s V g η=
      asepFiniteRangeTaggedPhysicalIncrement ρ s V z g η:=by
  unfold asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation asepFiniteRangeTaggedPhysicalIncrement
  dsimp only
  cases h:η (squeezeSite z) <;> simp [h,actualBulkOccupancy]

theorem asepFiniteRangeFiniteArrowGeneratorExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ)
    (S:Site→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀z∈D,actualPalmBulkAffectedSites V z⊆S z) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    asepFiniteRangeFiniteArrowSum D p S F η-(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F η=
      asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  unfold asepFiniteRangeFiniteArrowSum asepFiniteRangeFiniteArrowRate asepFiniteRangePhysicalCylinderGenerator
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [asepFiniteRangePhysicalDirectionGenerator,tsum_eq_sum (s:=S z)
    (fun x hx=>actualPalmBulkPhysicalIncrementOutside ρ hρ hρ1 V _ x g hG η (fun he=>hx (hS z hz he)))]
  simp_rw [←asepFiniteRangeArrowBulkUpdateIncrement,←asepFiniteRangeArrowTagUpdateIncrement]
  change (p z:ℂ)*((∑x∈S z,F (asepFiniteRangeArrowUpdate (z,some x) η))+F (asepFiniteRangeArrowUpdate (z,none) η))-
    (p z:ℂ)*(((S z).card:ℂ)+1)*F η=
    (p z:ℂ)*((∑x∈S z,(F (asepFiniteRangeArrowUpdate (z,some x) η)-F η))+
      (F (asepFiniteRangeArrowUpdate (z,none) η)-F η))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem asepFiniteRangeFiniteArrowSumBound (D:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z) (S:Site→Finset Site)
    (F:ActualPalmObservable) (M:ℝ) (hM:∀η,‖F η‖≤M) (η:Site→Bool):
    ‖asepFiniteRangeFiniteArrowSum D p S F η‖≤asepFiniteRangeFiniteArrowRate D p S*M:=by
  unfold asepFiniteRangeFiniteArrowSum asepFiniteRangeFiniteArrowRate
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
  calc
    _≤p i*(‖∑x∈S i,F (asepFiniteRangeArrowUpdate (i,some x) η)‖+‖F (asepFiniteRangeArrowUpdate (i,none) η)‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (hp i)
    _≤p i*((∑x∈S i,‖F (asepFiniteRangeArrowUpdate (i,some x) η)‖)+M):=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_le _ _) (hM _)) (hp i)
    _≤p i*((∑x∈S i,M)+M):=mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum (fun x hx=>hM _)) _) (hp i)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul];push_cast;ring

#print axioms asepFiniteRangeFiniteArrowRate
#print axioms asepFiniteRangeFiniteArrowSum
#print axioms asepFiniteRangeArrowBulkUpdateIncrement
#print axioms asepFiniteRangeArrowTagUpdateIncrement
#print axioms asepFiniteRangeFiniteArrowGeneratorExact
#print axioms asepFiniteRangeFiniteArrowSumBound
end
end ASEPTwoPin
