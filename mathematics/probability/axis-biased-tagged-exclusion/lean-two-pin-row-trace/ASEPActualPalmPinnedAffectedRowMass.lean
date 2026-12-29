import ASEPActualPalmPinnedLowRowEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPinnedParentRowMask (m:ℕ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if B.card=m ∧ ∃ y∈B,y.2∈D then pinSlice z g B else 0

theorem actualPinnedParentRowMass (m:ℕ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ):
    (∑' B,ENNReal.ofReal (‖actualPinnedParentRowMask m z D g B‖^2))≤rowHitMass (m+1) g z D:=by
  let F:=fun B=>ENNReal.ofReal (‖actualPinnedParentRowMask m z D g B‖^2)
  let e:=fun B:{B:Finset Site//z∉B}=>insert z B.val
  have hs:Function.support F⊆{B|z∉B}:=by
    intro B h;by_contra hz
    have hz':z∈B:=by simpa using hz
    exact h (by unfold F actualPinnedParentRowMask pinSlice; simp [hz'])
  change (∑'B,F B)≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  unfold rowHitMass
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away z) _)
  apply ENNReal.tsum_le_tsum;intro B
  unfold F actualPinnedParentRowMask
  by_cases hb:B.val.card=m ∧ ∃y∈B.val,y.2∈D
  · rw [if_pos hb]
    obtain ⟨hc,y,hy,hd⟩:=hb
    have hne:y≠z:=fun h=>B.property (h ▸ hy)
    have ha:(insert z B.val).card=m+1 ∧ z∈insert z B.val ∧
      ∃y∈insert z B.val,y≠z∧y.2∈D:=by
      exact ⟨by rw [Finset.card_insert_of_notMem B.property,hc],Finset.mem_insert_self _ _,
        y,Finset.mem_insert_of_mem hy,hne,hd⟩
    rw [if_pos ha]
    unfold pinSlice;rw [if_neg (show z∉B.val from B.property)]
  · rw [if_neg hb];simp

theorem actualPinnedParentRowMassBound (m:ℕ) (z:Site) (D:Finset ℤ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hG:∀B,B.card≠m+1→g B=0):
    (∑'B,ENNReal.ofReal (‖actualPinnedParentRowMask m z D g B‖^2))≤
      (D.card:ℝ≥0∞)*4*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) g:=by
  apply (actualPinnedParentRowMass m z D g).trans
  simpa using actualAffectedRowsTrace (m+1) g hG hg z D

theorem actualOrientedConveyorOffRows (rev:Bool) (B:Finset Site)
    (hB:¬∃y∈B,y.2∈({-1,0}:Finset ℤ)):
    actualOrientedConveyor rev B=B:=by
  have h (y:Site) (hy:y∈B):¬onConveyor y:=by
    intro hc;exact hB ⟨y,hy,by simpa using hc.2⟩
  cases rev
  · change B.map successorEquiv.toEmbedding=B
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change successorSite y∈B
      simpa [successorSite,h y hy] using hy
    · intro hx
      exact ⟨x,hx,by change successorSite x=x;simp [successorSite,h x hx]⟩
  · change B.map successorEquiv.symm.toEmbedding=B
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change predecessorSite y∈B
      simpa [predecessorSite,h y hy] using hy
    · intro hx
      exact ⟨x,hx,by change predecessorSite x=x;simp [predecessorSite,h x hx]⟩

#print axioms actualPinnedParentRowMassBound
#print axioms actualOrientedConveyorOffRows
end
end ASEPTwoPin
