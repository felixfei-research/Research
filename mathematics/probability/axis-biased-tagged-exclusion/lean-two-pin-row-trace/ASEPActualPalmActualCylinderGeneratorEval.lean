import ASEPActualPalmCylinderGeneratorSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBulkPhysicalSiteIncrement (ρ s:ℝ) (V:Finset Site) (z x:Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  if x=0∨x= -z then 0 else
    let a:=squeezeSite x
    let b:=squeezeSite (x+z)
    (actualBulkOccupancy (η a):ℂ)*(1-(actualBulkOccupancy (η b):ℂ))*
      (actualCylinderEval ρ s V g (η∘Equiv.swap a b)-actualCylinderEval ρ s V g η)

theorem actualPalmBulkSiteOperatorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (z x:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmBulkSiteCylinderSupport V z x) (actualPalmBulkSiteOperator ρ z x g) η=
      actualPalmBulkPhysicalSiteIncrement ρ s V z x g η:=by
  dsimp only
  unfold actualPalmBulkSiteOperator actualPalmBulkPhysicalSiteIncrement
  split_ifs
  · unfold actualCylinderEval
    simp
  · exact actualBulkDirectedMarkCylinderEval ρ hρ hρ1 V _ _ g hG η

theorem actualPalmBulkPhysicalIncrementOutside (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (z x:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool) (hx:x∉actualPalmBulkAffectedSites V z):
    actualPalmBulkPhysicalSiteIncrement ρ (Real.sqrt (ρ*(1-ρ))) V z x g η=0:=by
  rw [←actualPalmBulkSiteOperatorEval ρ hρ hρ1 V z x g hG η,actualPalmBulkSiteOperatorOutside ρ V z x g hG hx]
  unfold actualCylinderEval
  simp

def actualPalmTaggedPhysicalIncrement (ρ s:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  (1-(actualBulkOccupancy (η (squeezeSite (actualPalmDirection j))):ℂ))*
      (actualCylinderEval ρ s V g (η∘actualPalmSiteEquiv j)-actualCylinderEval ρ s V g η)

def actualPalmPhysicalDirectionGenerator (ρ s:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  (∑'x:Site,actualPalmBulkPhysicalSiteIncrement ρ s V (actualPalmDirection j) x g η)+
    actualPalmTaggedPhysicalIncrement ρ s V j g η

theorem actualPalmDirectionGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (j:TaggedShiftKind)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmDirectionSupport V j) (actualPalmDirectionGenerator ρ V j g) η=
      actualPalmPhysicalDirectionGenerator ρ s V j g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  unfold actualPalmDirectionGenerator actualPalmPhysicalDirectionGenerator
  rw [actualCylinderEvalAdd,actualCylinderEvalSum,
    ←actualCylinderEvalEnlarge ρ s (actualTagMarkCylinderSupport V j) (actualPalmDirectionSupport V j) Finset.subset_union_right
      _ (actualPalmTaggedMarkCylinderSupport ρ V j g hG),actualPalmTaggedMarkCylinderEval ρ hρ hρ1 V j g hG η]
  unfold actualPalmTaggedPhysicalIncrement
  rw [tsum_eq_sum (s:=actualPalmBulkAffectedSites V (actualPalmDirection j)) (actualPalmBulkPhysicalIncrementOutside ρ hρ hρ1 V (actualPalmDirection j) · g hG η)]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [←actualCylinderEvalEnlarge ρ s _ (actualPalmDirectionSupport V j) (actualPalmBulkSiteCylinderSupportSubset V j x hx)
    _ (actualPalmBulkSiteOperatorSupport ρ V (actualPalmDirection j) x g hG),actualPalmBulkSiteOperatorEval ρ hρ hρ1 V _ x g hG]

def actualPalmPhysicalCylinderGenerator (ρ s:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*actualPalmPhysicalDirectionGenerator ρ s V (actualNearestTagKind i) g η

theorem actualPalmCylinderGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) η=
      actualPalmPhysicalCylinderGenerator ρ s p V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  unfold actualPalmCylinderGenerator actualPalmPhysicalCylinderGenerator
  rw [actualCylinderEvalSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualCylinderEvalScale,←actualCylinderEvalEnlarge ρ s _ (actualPalmCylinderSupport V)
    (fun x hx=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩) _ (actualPalmDirectionGeneratorSupport ρ V _ g hG),
    actualPalmDirectionGeneratorEval ρ hρ hρ1 V _ g hG]

def actualPalmPhysicalReflectedGenerator (ρ s:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  ∑i:Fin 4,(p i:ℂ)*actualPalmPhysicalDirectionGenerator ρ s V (actualPalmReverseTagKind (actualNearestTagKind i)) g η

theorem actualPalmReflectedGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualPalmReflectedCylinderSupport V) (actualPalmCylinderReflectedGenerator ρ p V g) η=
      actualPalmPhysicalReflectedGenerator ρ s p V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  unfold actualPalmCylinderReflectedGenerator actualPalmPhysicalReflectedGenerator
  rw [actualCylinderEvalSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualCylinderEvalScale,←actualCylinderEvalEnlarge ρ s _ (actualPalmReflectedCylinderSupport V)
    (fun x hx=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩) _ (actualPalmDirectionGeneratorSupport ρ V _ g hG),
    actualPalmDirectionGeneratorEval ρ hρ hρ1 V _ g hG]

#print axioms actualPalmBulkSiteOperatorEval
#print axioms actualPalmDirectionGeneratorEval
#print axioms actualPalmCylinderGeneratorEval
#print axioms actualPalmReflectedGeneratorEval
end
end ASEPTwoPin
