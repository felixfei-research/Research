import ASEPActualVacancyCreationLow
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
def actualCloudPermutation (e:Site≃Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  g (B.map e.symm.toEmbedding)

theorem actualCloudPinMembership (e:Site≃Site) (a:Site) (B:Finset Site):
    e.symm a∈B.map e.symm.toEmbedding ↔ a∈B:=by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩:=Finset.mem_map.mp h
    have he':e.symm b=e.symm a:=he
    rwa [e.symm.injective he'] at hb
  · intro h
    exact Finset.mem_map.mpr ⟨a,h,rfl⟩

theorem actualPinPermutationCovariant (e:Site≃Site) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a (actualCloudPermutation e g) B=actualCloudPermutation e (pinSlice (e.symm a) g) B:=by
  unfold actualCloudPermutation
  by_cases ha:a∈B
  · have h: e.symm a∈B.map e.symm.toEmbedding:=(actualCloudPinMembership e a B).2 ha
    simp [pinSlice,ha]
  · have h: e.symm a∉B.map e.symm.toEmbedding:=fun hh=>ha ((actualCloudPinMembership e a B).1 hh)
    unfold pinSlice
    rw [if_neg ha,if_neg h]
    change g ((insert a B).map e.symm.toEmbedding)=_
    rw [Finset.map_insert]
    rfl

theorem actualPinPermutationShiftDifference (e:Site≃Site) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a (fun A=>actualCloudPermutation e g A-g A) B=
      (actualCloudPermutation e (pinSlice (e.symm a) g) B-pinSlice (e.symm a) g B)
       +(pinSlice (e.symm a) g B-pinSlice a g B):=by
  rw [show pinSlice a (fun A=>actualCloudPermutation e g A-g A) B =
    pinSlice a (actualCloudPermutation e g) B-pinSlice a g B by unfold pinSlice;split_ifs <;> simp]
  rw [actualPinPermutationCovariant]
  ring

#print axioms actualPinPermutationCovariant
#print axioms actualPinPermutationShiftDifference
end
end ASEPTwoPin
