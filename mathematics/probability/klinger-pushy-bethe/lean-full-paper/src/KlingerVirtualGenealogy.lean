import KlingerVirtualBlockBijection

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem virtualTokenLabel_bit (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) : η (Sum.inl (virtualTokenLabel v))=true := by
  obtain ⟨j,hj,hsite⟩:=(virtualSeen_iff hb r η _ _).mp (virtualToken_site_seen hb r η v)
  exact (virtualLabel_read_at_consumption hb r η v j hj hsite).2

theorem initial_label_exists (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (i : ℕ) (hi:i<VacancyMachine.initialCount b k) (h : η (Sum.inl [i])=true) :
    ∃ v : VirtualToken hb r η,virtualTokenLabel v=[i] := by
  let ω:=virtualPhysicalField hb r η
  let R:=ReadBlock.start (initialBlock b k)
  have hr:(virtualRun hb r η 0).machine=.reading R := rfl
  have hcard : R.remaining.card=VacancyMachine.initialCount b k := by
    simp [R,ReadBlock.start,initialBlock,VacancyMachine.initialCount,root_region_card]
  have hi':i<R.remaining.card:=by rwa [hcard]
  let a:=virtualBlockSite hb r η 0 i
  have ha:= (virtualBlockSite_exact hb r η 0 R hr i hi').2
  have hbit:=virtualBlockSite_bit hb r η 0 R hr i hi'
  have hparent:(virtualRun hb r η 0).ledger.parent=[] := rfl
  have hindex:(virtualRun hb r η 0).ledger.index=0 := rfl
  rw [hparent,hindex,zero_add,List.nil_append,h] at hbit
  have ht : a∈(physicalSearchRun hb r.toPolicy ω 0).tokens :=
    Finset.mem_filter.mpr ⟨ha,hbit⟩
  obtain ⟨m,_,hm,hsite⟩ := token_eventually_consumed hb r ω 0 ht
  let v : VirtualToken hb r η := ⟨m,hm⟩
  refine ⟨v,?_⟩
  have hbefore : 0+i<blockTime b k v.val := by unfold blockTime; omega
  have he:=virtualToken_label_in_block hb r η v 0 R hr i hi' hbefore hsite.symm
  simpa [hparent,hindex] using he

theorem virtualChild_label_exact (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (e : {e // e∈actualBornSet hb r (virtualPhysicalField hb r η)}) :
    ∃ i<b^(k+1), virtualTokenLabel (actualChild hb r _ e)=virtualTokenLabel e.val.1++[i] := by
  let ω:=virtualPhysicalField hb r η
  let v:=e.val.1
  let w:=actualChild hb r ω e
  let n:=blockTime b k v.val
  let B:=(physicalSearchRun hb r.toPolicy ω v.val).nextBlock hb r.toPolicy v.property
  let R:=ReadBlock.start B
  have hr : (virtualRun hb r η n).machine=.reading R := virtualToken_block hb r η v
  have hs : w.site∈B.sites := by
    rw [actualChild_site hb r ω e]
    exact v.birth_mem_layer e.val.2
  obtain ⟨i,hi,he⟩ := virtualBlockSite_surjective hb r η n B hr w.site hs
  have hcard:B.sites.card=b^(k+1):=SearchState.nextBlock_count _ hb r.toPolicy v.property
  have hbefore : n+i<blockTime b k w.val := by
    have hlt:=actualChild_later hb r ω e
    have h := Nat.mul_le_mul_left (b^(k+1)) hlt
    rw [Nat.mul_succ] at h
    have hi':i<b^(k+1):=by rwa [hcard] at hi
    unfold n blockTime
    dsimp [v,w]
    omega
  have hdata:=virtualToken_label_in_block hb r η w n R hr i hi hbefore he
  rw [(virtualToken_label_data hb r η v).2,zero_add] at hdata
  exact ⟨i,by rwa [hcard] at hi,hdata⟩

theorem virtualChild_label_exists (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) (i : ℕ) (hi:i<b^(k+1))
    (h : η (Sum.inl (virtualTokenLabel v++[i]))=true) :
    ∃ e : {e // e∈actualBornSet hb r (virtualPhysicalField hb r η)},
      e.val.1=v ∧ virtualTokenLabel (actualChild hb r _ e)=virtualTokenLabel v++[i] := by
  let ω:=virtualPhysicalField hb r η
  let n:=blockTime b k v.val
  let B:=(physicalSearchRun hb r.toPolicy ω v.val).nextBlock hb r.toPolicy v.property
  let R:=ReadBlock.start B
  have hr:(virtualRun hb r η n).machine=.reading R := virtualToken_block hb r η v
  have hcard : B.sites.card=b^(k+1) := SearchState.nextBlock_count _ hb r.toPolicy v.property
  have hi':i<R.remaining.card:=by change i<B.sites.card; rwa [hcard]
  let t:=virtualBlockSite hb r η n i
  have ht : t∈descLayer b v.vertex (k+1) := (virtualBlockSite_exact hb r η n R hr i hi').2
  obtain ⟨s,hs⟩:=slotWord_surj_layer ht
  have hbit:=virtualBlockSite_bit hb r η n R hr i hi'
  rw [(virtualToken_label_data hb r η v).2,zero_add] at hbit
  change ω (Sum.inl t)=η (Sum.inl (virtualTokenLabel v++[i])) at hbit
  rw [h] at hbit
  let e : {e // e∈actualBornSet hb r ω}:=⟨(v,s),by change ω (Sum.inl (v.vertex++slotWord s))=true; rwa [←hs]⟩
  refine ⟨e,rfl,?_⟩
  let w:=actualChild hb r ω e
  have hsite:w.site=t:=(actualChild_site hb r ω e).trans hs.symm
  have hbefore : n+i<blockTime b k w.val := by
    have hlt:=actualChild_later hb r ω e
    have h := Nat.mul_le_mul_left (b^(k+1)) hlt
    rw [Nat.mul_succ] at h
    have hi'' : i<b^(k+1) := hi
    unfold n blockTime
    dsimp [w]
    change VacancyMachine.initialCount b k+b^(k+1)*v.val+i < VacancyMachine.initialCount b k+b^(k+1)*(actualChild hb r ω e).val
    change b^(k+1)*v.val+b^(k+1)≤b^(k+1)*(actualChild hb r ω e).val at h
    omega
  have he:=virtualToken_label_in_block hb r η w n R hr i hi' hbefore hsite.symm
  rw [(virtualToken_label_data hb r η v).2,zero_add] at he
  exact he

#print axioms initial_label_exists
#print axioms virtualChild_label_exact
#print axioms virtualChild_label_exists
end PushyBethe
