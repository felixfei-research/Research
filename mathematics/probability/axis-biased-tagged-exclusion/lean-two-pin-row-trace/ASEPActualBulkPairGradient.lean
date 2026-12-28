import ASEPActualRPSquaredCutoffGlobalStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev ActualBulkChildPair (n:ℕ) (v:Site):={B:Finset Site // B.card=n+1 ∧ (0,0)∈B ∧ v∈B}

def actualBulkParentMarked (n:ℕ) (v:Site) (B:ActualBulkChildPair n v):JointMarkedBase:=
  ⟨(((0,0),v),B.val.erase v),rfl⟩

theorem actualBulkParentMarked_inj (n:ℕ) (v:Site):Function.Injective (actualBulkParentMarked n v):=by
  intro B C h
  have he:=congrArg (fun a:JointMarkedBase=>a.val.2) h
  change B.val.erase v=C.val.erase v at he
  apply Subtype.ext
  rw [←Finset.insert_erase B.property.2.2,←Finset.insert_erase C.property.2.2,he]

theorem actualBulkParentSwap (n:ℕ) (v:Site) (hv:v≠(0,0)) (B:ActualBulkChildPair n v):
    swapSet (0,0) v (B.val.erase v)=B.val.erase (0,0):=by
  classical
  let A:Finset Site:=(B.val.erase v).erase (0,0)
  have h0:(0,0)∈B.val.erase v:=Finset.mem_erase.mpr ⟨Ne.symm hv,B.property.2.1⟩
  have h1:insert (0,0) A=B.val.erase v:=Finset.insert_erase h0
  have h2:insert v A=B.val.erase (0,0):=by
    have he:A=(B.val.erase (0,0)).erase v:=by unfold A;ext x;simp only [Finset.mem_erase];tauto
    rw [he,Finset.insert_erase (Finset.mem_erase.mpr ⟨hv,B.property.2.2⟩)]
  rw [←h1,swap_insert_endpoint _ _ _ (Finset.notMem_erase _ _) (by exact fun h=>Finset.notMem_erase v B.val (Finset.mem_of_mem_erase h)),h2]

theorem actualBulkParentGradientMass (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v) (f:Finset Site→ℂ):
    (∑' B:ActualBulkChildPair n v,ENNReal.ofReal (‖f (B.val.erase v)-f (B.val.erase (0,0))‖^2))≤actualFiberEnergy n f:=by
  have hterm:∀B:ActualBulkChildPair n v,ENNReal.ofReal (‖f (B.val.erase v)-f (B.val.erase (0,0))‖^2)=
      fullMarkedMass n f (actualBulkParentMarked n v B).val:=by
    intro B
    unfold fullMarkedMass actualBulkParentMarked
    have hc:(B.val.erase v).card=n:=by rw [Finset.card_erase_of_mem B.property.2.2,B.property.1,Nat.add_sub_cancel]
    rw [if_pos ⟨hvN,hc⟩]
    unfold markedNorm
    rw [actualBulkParentSwap n v hv B]
  simp_rw [hterm]
  unfold actualFiberEnergy
  exact ENNReal.tsum_comp_le_tsum_of_injective (actualBulkParentMarked_inj n v) _

theorem actualBulkChildPairMass (n:ℕ) (v:Site) (hv:v≠(0,0)) (g:Finset Site→ℂ):
    (∑' B:ActualBulkChildPair n v,ENNReal.ofReal (‖g B.val‖^2))=actualFiberPairSq (n+1) g v:=by
  classical
  unfold actualFiberPairSq
  let S:Set (Finset Site):={B|B.card=n+1∧(0,0)∈B∧v∈B}
  have hs:Function.support (actualFiberPairTerm (n+1) g v)⊆S:=by
    intro B hB
    by_contra hh
    change ¬(B.card=n+1∧(0,0)∈B∧v∈B) at hh
    exact hB (by unfold actualFiberPairTerm;rw [if_neg (fun h=>hh h.2)])
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply tsum_congr
  intro B
  symm;unfold actualFiberPairTerm
  rw [if_pos ⟨hv,B.property⟩]

#print axioms actualBulkParentGradientMass
#print axioms actualBulkChildPairMass
end
end ASEPTwoPin
