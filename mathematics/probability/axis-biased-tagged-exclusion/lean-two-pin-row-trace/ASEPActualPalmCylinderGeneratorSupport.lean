import ASEPActualPalmFiniteCylinderOperator
import ASEPActualPalmPhysicalCylinderInner
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBulkSiteCylinderSupport (V:Finset Site) (z x:Site):Finset Site:=
  actualBulkMarkCylinderSupport V (squeezeSite x) (squeezeSite (x+z))

theorem actualPalmBulkSiteOperatorSupport (ρ:ℝ) (V:Finset Site) (z x:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualPalmBulkSiteCylinderSupport V z x→actualPalmBulkSiteOperator ρ z x g B=0:=by
  intro B hB
  unfold actualPalmBulkSiteOperator
  split_ifs
  · rfl
  · exact actualBulkDirectedMarkCylinderSupport ρ V _ _ g hG B hB

def actualPalmDirectionSupport (V:Finset Site) (j:TaggedShiftKind):Finset Site:=
  ((actualPalmBulkAffectedSites V (actualPalmDirection j)).biUnion (actualPalmBulkSiteCylinderSupport V (actualPalmDirection j)))∪
    actualTagMarkCylinderSupport V j

theorem actualPalmBulkSiteCylinderSupportSubset (V:Finset Site) (j:TaggedShiftKind) (x:Site)
    (hx:x∈actualPalmBulkAffectedSites V (actualPalmDirection j)):
    actualPalmBulkSiteCylinderSupport V (actualPalmDirection j) x⊆actualPalmDirectionSupport V j:=by
  intro y hy
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)

theorem actualPalmDirectionGeneratorSupport (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualPalmDirectionSupport V j→actualPalmDirectionGenerator ρ V j g B=0:=by
  intro B hB
  unfold actualPalmDirectionGenerator
  have h1:(∑x∈actualPalmBulkAffectedSites V (actualPalmDirection j),actualPalmBulkSiteOperator ρ (actualPalmDirection j) x g B)=0:=by
    apply Finset.sum_eq_zero
    intro x hx
    exact actualPalmBulkSiteOperatorSupport ρ V _ x g hG B (fun h=>hB (h.trans (actualPalmBulkSiteCylinderSupportSubset V j x hx)))
  rw [h1,actualPalmTaggedMarkCylinderSupport ρ V j g hG B (fun h=>hB (h.trans Finset.subset_union_right))]
  simp

def actualPalmCylinderSupport (V:Finset Site):Finset Site:=
  Finset.univ.biUnion fun i:Fin 4=>actualPalmDirectionSupport V (actualNearestTagKind i)

def actualPalmReflectedCylinderSupport (V:Finset Site):Finset Site:=
  Finset.univ.biUnion fun i:Fin 4=>actualPalmDirectionSupport V (actualPalmReverseTagKind (actualNearestTagKind i))

theorem actualPalmCylinderGeneratorSupport (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualPalmCylinderSupport V→actualPalmCylinderGenerator ρ p V g B=0:=by
  intro B hB
  unfold actualPalmCylinderGenerator
  apply Finset.sum_eq_zero;intro i _
  rw [actualPalmDirectionGeneratorSupport ρ V _ g hG B (fun h=>hB (h.trans (fun x hx=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))),mul_zero]

theorem actualPalmReflectedGeneratorSupport (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualPalmReflectedCylinderSupport V→actualPalmCylinderReflectedGenerator ρ p V g B=0:=by
  intro B hB
  unfold actualPalmCylinderReflectedGenerator
  apply Finset.sum_eq_zero;intro i _
  rw [actualPalmDirectionGeneratorSupport ρ V _ g hG B (fun h=>hB (h.trans (fun x hx=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))),mul_zero]

theorem actualCylinderEvalSum {ι:Type*} (ρ s:ℝ) (V:Finset Site) (I:Finset ι) (f:ι→Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (fun B=>∑i∈I,f i B) η=∑i∈I,actualCylinderEval ρ s V (f i) η:=by
  unfold actualCylinderEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actualCylinderEvalAdd (ρ s:ℝ) (V:Finset Site) (u v:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (fun B=>u B+v B) η=actualCylinderEval ρ s V u η+actualCylinderEval ρ s V v η:=by
  unfold actualCylinderEval
  simp_rw [add_mul,Finset.sum_add_distrib]

theorem actualCylinderEvalScale (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool) (c:ℂ):
    actualCylinderEval ρ s V (fun B=>c*g B) η=c*actualCylinderEval ρ s V g η:=by
  unfold actualCylinderEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro B _;ring

#print axioms actualPalmDirectionGeneratorSupport
#print axioms actualPalmCylinderGeneratorSupport
#print axioms actualPalmReflectedGeneratorSupport
end
end ASEPTwoPin
