import KlingerVirtualBoundary

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def blockTime (b k m : ℕ) : ℕ := VacancyMachine.initialCount b k+b^(k+1)*m

theorem active_prior (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (m : ℕ) (hm : activeAt hb r ω m) {j : ℕ} (hj : j≤m) : activeAt hb r ω j := by
  by_contra h
  have he:=physicalRun_empty_stays hb r.toPolicy ω hj (Finset.not_nonempty_iff_eq_empty.mp h)
  apply h
  unfold activeAt at hm ⊢
  rwa [←he]

abbrev VirtualToken (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) :=
  ActualToken hb r (virtualPhysicalField hb r η)

def virtualTokenLabel {hb : 0<b} {r : LocalRoute b k} {η : Address ⊕ ℕ→Bool}
    (v : VirtualToken hb r η) : Address :=
  (virtualRun hb r η (blockTime b k v.val)).ledger.parent

theorem virtualToken_block (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) :
    (virtualRun hb r η (blockTime b k v.val)).machine=.reading
      (ReadBlock.start ((physicalSearchRun hb r.toPolicy (virtualPhysicalField hb r η) v.val).nextBlock
        hb r.toPolicy v.property)) := by
  rw [virtualRun_machine,blockTime,physicalMicro_block_boundary hb r.toPolicy _ _
    (fun j hj=>active_prior hb r _ v.val v.property hj.le)]
  rw [VacancyMachine.finish,dif_pos (show (physicalSearchRun hb r.toPolicy (virtualPhysicalField hb r η) v.val).tokens.Nonempty from v.property)]

theorem virtualToken_label_data (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) :
    virtualTokenLabel v=(virtualRun hb r η (blockTime b k v.val)).ledger.label v.site ∧
      (virtualRun hb r η (blockTime b k v.val)).ledger.index=0 := by
  let ω:=virtualPhysicalField hb r η
  let m:=v.val
  by_cases hm:m=0
  · have h0 : v.val=0 := hm
    have hr : (virtualRun hb r η 0).machine=.reading (ReadBlock.start (initialBlock b k)) := rfl
    have hn : (physicalBlockCommit (initialBlock b k) ω).tokens.Nonempty := by
      have hv:=v.property
      unfold activeAt at hv
      rw [h0] at hv
      exact hv
    have h := virtualBlock_complete hb r η 0 (ReadBlock.start (initialBlock b k)) hr
      (Finset.card_pos.mpr (initialBlock b k).positive) hn
    have ht : 0+(ReadBlock.start (initialBlock b k)).remaining.card=VacancyMachine.initialCount b k := by
      simp [ReadBlock.start,initialBlock,VacancyMachine.initialCount,root_region_card]
    rw [ht] at h
    have hv : v=(⟨0,hn⟩ : VirtualToken hb r η) := Subtype.ext h0
    rw [hv]
    simpa [virtualTokenLabel,ActualToken.site,consumedToken,blockTime] using h
  · let j:=m-1
    have hj:j+1=v.val := by dsimp [j,m] at *; omega
    have hjact:=active_prior hb r ω v.val v.property (by omega : j≤v.val)
    let u : VirtualToken hb r η := ⟨j,hjact⟩
    let R:=ReadBlock.start ((physicalSearchRun hb r.toPolicy ω j).nextBlock hb r.toPolicy hjact)
    have hr:(virtualRun hb r η (blockTime b k j)).machine=.reading R := virtualToken_block hb r η u
    have hR : physicalBlockCommit R.plan ω=physicalSearchRun hb r.toPolicy ω v.val := by
      rw [←hj,physicalSearchRun_step hb r.toPolicy ω j hjact]
      rfl
    have hn : (physicalBlockCommit R.plan ω).tokens.Nonempty := hR.symm ▸ v.property
    have hh:=virtualBlock_complete hb r η (blockTime b k j) R hr (Finset.card_pos.mpr R.pending) hn
    have ht : blockTime b k j+R.remaining.card=blockTime b k v.val := by
      change blockTime b k j+((physicalSearchRun hb r.toPolicy ω j).nextBlock hb r.toPolicy hjact).sites.card=_
      rw [SearchState.nextBlock_count,←hj]
      unfold blockTime; ring
    rw [ht] at hh
    have hEq {S T : SearchState b k} (he:S=T) (hS:S.tokens.Nonempty) (hT:T.tokens.Nonempty) :
        r.terminal (S.eligibleChoice hS) (S.available (S.eligibleChoice hS)) =
        r.terminal (T.eligibleChoice hT) (T.available (T.eligibleChoice hT)) := by subst T; rfl
    have hsite : r.terminal ((physicalBlockCommit R.plan ω).eligibleChoice hn)
        ((physicalBlockCommit R.plan ω).available ((physicalBlockCommit R.plan ω).eligibleChoice hn))=v.site :=
      hEq hR hn v.property
    change (virtualRun hb r η (blockTime b k v.val)).ledger.parent=
      (virtualRun hb r η (blockTime b k v.val)).ledger.label (r.terminal ((physicalBlockCommit R.plan ω).eligibleChoice hn)
        ((physicalBlockCommit R.plan ω).available ((physicalBlockCommit R.plan ω).eligibleChoice hn))) ∧ _ at hh
    rw [hsite] at hh
    exact hh

#print axioms virtualToken_label_data
end PushyBethe
