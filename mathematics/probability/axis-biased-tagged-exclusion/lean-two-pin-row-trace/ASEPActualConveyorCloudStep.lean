import ASEPActualConveyorCloudCut
import ASEPActualPinSliceBondEnergy
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

theorem advance_step (x:ℤ) (p:Site) :
    advanceCut (x-1) p=Equiv.swap (conveyorSite x) (conveyorSite (x+1)) (advanceCut x p) := by
  by_cases hp:p=conveyorSite x
  · subst p
    rw [advance_active,Equiv.swap_apply_left,advance_index,if_pos (by omega)]
  · have hm:advanceCut x p≠conveyorSite x:=fun h=>hp (advance_inj x (h.trans (advance_active x).symm))
    rw [Equiv.swap_apply_of_ne_of_ne hm (advance_missing x p)]
    by_cases hon:onConveyor p
    · have hn:conveyorIndex p≠x:=fun h=>hp (by rw [←h,conveyorIndex_site p hon])
      rw [←conveyorIndex_site p hon,advance_index,advance_index]
      split_ifs <;> congr 1 <;> omega
    · simp [advanceCut,hon]

theorem cloudCut_step (x:ℤ) (B:Finset Site) :
    cloudCut (x-1) B=swapSet (conveyorSite x) (conveyorSite (x+1)) (cloudCut x B) := by
  unfold cloudCut swapSet
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro p
  exact advance_step x p

theorem cloudCut_inactive (x:ℤ) (B:Finset Site) (hb:conveyorSite x∉B) : cloudCut (x-1) B=cloudCut x B := by
  rw [cloudCut_step]
  apply swapSet_fixed_of_both
  simp [cloudCut_active,hb,cloudCut_missing]

def conveyorIndices (B:Finset Site) : Finset ℤ := by
  classical
  exact (B.filter onConveyor).image conveyorIndex

theorem conveyorIndices_mem (B:Finset Site) (x:ℤ) : x∈conveyorIndices B↔conveyorSite x∈B := by
  classical
  rw [conveyorIndices,Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [conveyorIndex_site p (Finset.mem_filter.mp hp).2]
    exact (Finset.mem_filter.mp hp).1
  · intro h
    exact ⟨conveyorSite x,Finset.mem_filter.mpr ⟨h,conveyorSite_on x⟩,conveyorSite_index x⟩

theorem conveyorIndices_card (B:Finset Site) : (conveyorIndices B).card≤B.card :=by
  classical
  unfold conveyorIndices
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

def successorSite (p:Site) : Site := by
  classical
  exact if onConveyor p then conveyorSite (conveyorIndex p+1) else p

def predecessorSite (p:Site) : Site := by
  classical
  exact if onConveyor p then conveyorSite (conveyorIndex p-1) else p

theorem successor_predecessor (p:Site) : successorSite (predecessorSite p)=p := by
  by_cases hp:onConveyor p
  · simp [successorSite,predecessorSite,hp,conveyorSite_on,conveyorSite_index,conveyorIndex_site p hp]
  · simp [successorSite,predecessorSite,hp]

theorem predecessor_successor (p:Site) : predecessorSite (successorSite p)=p := by
  by_cases hp:onConveyor p
  · simp [successorSite,predecessorSite,hp,conveyorSite_on,conveyorSite_index,conveyorIndex_site p hp]
  · simp [successorSite,predecessorSite,hp]

def successorEquiv : Site≃Site := ⟨successorSite,predecessorSite,predecessor_successor,successor_predecessor⟩

def successorCloud (B:Finset Site) : Finset Site := B.map successorEquiv.toEmbedding

theorem cloudCut_high (x:ℤ) (B:Finset Site) (hx:∀ k∈conveyorIndices B,k≤x) : cloudCut x B=B := by
  ext p;unfold cloudCut
  constructor
  · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    by_cases hon:onConveyor q
    · have hidx:conveyorIndex q∈conveyorIndices B:=(conveyorIndices_mem _ _).mpr (by rwa [conveyorIndex_site q hon])
      simpa [advanceCut,hon,not_lt.mpr (hx _ hidx)] using hq
    · simpa [advanceCut,hon] using hq
  · intro hp
    refine Finset.mem_map.mpr ⟨p,hp,?_⟩
    by_cases hon:onConveyor p
    · have hidx:conveyorIndex p∈conveyorIndices B:=(conveyorIndices_mem _ _).mpr (by rwa [conveyorIndex_site p hon])
      simp [advanceCut,hon,not_lt.mpr (hx _ hidx)]
    · simp [advanceCut,hon]

theorem cloudCut_low (x:ℤ) (B:Finset Site) (hx:∀ k∈conveyorIndices B,x<k) : cloudCut x B=successorCloud B := by
  have he :∀ p∈B,advanceCut x p=successorSite p:=by
    intro p hp
    by_cases hon:onConveyor p
    · have hidx:conveyorIndex p∈conveyorIndices B:=(conveyorIndices_mem _ _).mpr (by rwa [conveyorIndex_site p hon])
      simp [advanceCut,successorSite,hon,hx _ hidx]
    · simp [advanceCut,successorSite,hon]
  ext p;unfold cloudCut successorCloud
  constructor
  · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q,hq,(he q hq).symm⟩
  · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q,hq,he q hq⟩

#print axioms cloudCut_step
#print axioms conveyorIndices_mem
#print axioms successorCloud
#print axioms cloudCut_high
#print axioms cloudCut_low
end
end ASEPTwoPin
