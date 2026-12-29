import ASEPFiniteRangeCylinderGeneratorAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
def asepFiniteRangeDirectionSupport (V:Finset Site) (z:Site):Finset Site:=
  ((actualPalmBulkAffectedSites V z).biUnion (actualPalmBulkSiteCylinderSupport V z))∪
    asepFiniteRangeTagSupport V z

theorem asepFiniteRangeBulkSiteSupportSubset (V:Finset Site) (z:Site) (x:Site)
    (hx:x∈actualPalmBulkAffectedSites V z):
    actualPalmBulkSiteCylinderSupport V z x⊆asepFiniteRangeDirectionSupport V z:=by
  intro y hy
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)

theorem asepFiniteRangeDirectionGeneratorSupport (ρ:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆asepFiniteRangeDirectionSupport V z→asepFiniteRangeDirectionGenerator ρ V z g B=0:=by
  intro B hB
  unfold asepFiniteRangeDirectionGenerator
  have h1:(∑x∈actualPalmBulkAffectedSites V z,actualPalmBulkSiteOperator ρ z x g B)=0:=by
    apply Finset.sum_eq_zero
    intro x hx
    exact actualPalmBulkSiteOperatorSupport ρ V _ x g hG B (fun h=>hB (h.trans (asepFiniteRangeBulkSiteSupportSubset V z x hx)))
  rw [h1,asepFiniteRangeTagMarkSupport ρ V z g hG B (fun h=>hB (h.trans Finset.subset_union_right))]
  simp


def asepFiniteRangeCylinderSupport (S:Finset Site) (V:Finset Site):Finset Site:=
  S.biUnion (asepFiniteRangeDirectionSupport V)

theorem asepFiniteRangeCylinderGeneratorSupport (ρ:ℝ) (S:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆asepFiniteRangeCylinderSupport S V→asepFiniteRangeCylinderGenerator ρ S p V g B=0:=by
  intro B hB
  unfold asepFiniteRangeCylinderGenerator
  apply Finset.sum_eq_zero;intro z hz
  rw [asepFiniteRangeDirectionGeneratorSupport ρ V z g hG B (fun h=>hB (h.trans (fun x hx=>Finset.mem_biUnion.mpr ⟨z,hz,hx⟩))),mul_zero]
def asepFiniteRangeTaggedPhysicalIncrement (ρ s:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  (1-(actualBulkOccupancy (η (squeezeSite z)):ℂ))*
      (actualCylinderEval ρ s V g (η∘asepFiniteRangePalmEquiv z)-actualCylinderEval ρ s V g η)

def asepFiniteRangePhysicalDirectionGenerator (ρ s:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  (∑'x:Site,actualPalmBulkPhysicalSiteIncrement ρ s V z x g η)+
    asepFiniteRangeTaggedPhysicalIncrement ρ s V z g η

theorem asepFiniteRangeDirectionGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (z:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeDirectionSupport V z) (asepFiniteRangeDirectionGenerator ρ V z g) η=
      asepFiniteRangePhysicalDirectionGenerator ρ s V z g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  unfold asepFiniteRangeDirectionGenerator asepFiniteRangePhysicalDirectionGenerator
  rw [actualCylinderEvalAdd,actualCylinderEvalSum,
    ←actualCylinderEvalEnlarge ρ s (asepFiniteRangeTagSupport V z) (asepFiniteRangeDirectionSupport V z) Finset.subset_union_right
      _ (asepFiniteRangeTagMarkSupport ρ V z g hG),asepFiniteRangeTagMarkCylinderEval ρ hρ hρ1 V z g hG η]
  unfold asepFiniteRangeTaggedPhysicalIncrement
  rw [tsum_eq_sum (s:=actualPalmBulkAffectedSites V z) (actualPalmBulkPhysicalIncrementOutside ρ hρ hρ1 V z · g hG η)]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [←actualCylinderEvalEnlarge ρ s _ (asepFiniteRangeDirectionSupport V z) (asepFiniteRangeBulkSiteSupportSubset V z x hx)
    _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG),actualPalmBulkSiteOperatorEval ρ hρ hρ1 V _ x g hG]

def asepFiniteRangePhysicalCylinderGenerator (ρ s:ℝ) (S:Finset Site) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℂ:=
  ∑z∈S,(p z:ℂ)*asepFiniteRangePhysicalDirectionGenerator ρ s V z g η

theorem asepFiniteRangeCylinderGeneratorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeCylinderSupport S V) (asepFiniteRangeCylinderGenerator ρ S p V g) η=
      asepFiniteRangePhysicalCylinderGenerator ρ s S p V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  unfold asepFiniteRangeCylinderGenerator asepFiniteRangePhysicalCylinderGenerator
  rw [actualCylinderEvalSum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [actualCylinderEvalScale,←actualCylinderEvalEnlarge ρ s _ (asepFiniteRangeCylinderSupport S V)
    (fun x hx=>Finset.mem_biUnion.mpr ⟨z,hz,hx⟩) _ (asepFiniteRangeDirectionGeneratorSupport ρ V z g hG),
    asepFiniteRangeDirectionGeneratorEval ρ hρ hρ1 V _ g hG]


#print axioms asepFiniteRangeDirectionSupport
#print axioms asepFiniteRangeBulkSiteSupportSubset
#print axioms asepFiniteRangeDirectionGeneratorSupport
#print axioms asepFiniteRangeCylinderSupport
#print axioms asepFiniteRangeCylinderGeneratorSupport
#print axioms asepFiniteRangeTaggedPhysicalIncrement
#print axioms asepFiniteRangePhysicalDirectionGenerator
#print axioms asepFiniteRangeDirectionGeneratorEval
#print axioms asepFiniteRangePhysicalCylinderGenerator
#print axioms asepFiniteRangeCylinderGeneratorEval
end
end ASEPTwoPin
