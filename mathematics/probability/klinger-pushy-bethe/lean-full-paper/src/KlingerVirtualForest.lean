import KlingerVirtualGenealogy

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def virtualRootField (η : Address ⊕ ℕ→Bool) (i : ℕ) : Address→Bool :=
  fun a=>η (Sum.inl (i::a))

theorem abstractOpen_child_iff (D : ℕ) (ω : Address→Bool) (a : Address) (j : ℕ) :
    abstractOpen D ω (a++[j]) ↔ abstractOpen D ω a ∧ j<D ∧ ω (a++[j])=true := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨⟨fun i hi=>ha i (List.mem_append_left _ hi),?_⟩,ha _ (by simp),?_⟩
    · intro i hi
      have hh:=h i (by simp; omega)
      rwa [List.take_append_of_le_length hi] at hh
    · have hh:=h (a++[j]).length le_rfl
      rwa [List.take_length] at hh
  · rintro ⟨⟨ha,h⟩,hj,hbit⟩
    refine ⟨?_,?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact ha i hi
      · simpa using (List.mem_singleton.mp hi ▸ hj)
    · intro i hi
      by_cases hl:i≤a.length
      · rw [List.take_append_of_le_length hl]
        exact h i hl
      · have he : i=(a++[j]).length := by simp at hi ⊢; omega
        rw [he,List.take_length]
        exact hbit

theorem initial_label_exact (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) (h : v.site∈frontierRegion b k (rootFrontier b)) :
    ∃ i<VacancyMachine.initialCount b k,virtualTokenLabel v=[i] := by
  let B:=initialBlock b k
  have hR:(virtualRun hb r η 0).machine=.reading (ReadBlock.start B) := rfl
  obtain ⟨i,hi,he⟩:=virtualBlockSite_surjective hb r η 0 B hR v.site h
  have hcard:B.sites.card=VacancyMachine.initialCount b k:=by simp [B,initialBlock,VacancyMachine.initialCount,root_region_card]
  have hbefore : 0+i<blockTime b k v.val := by unfold blockTime; rw [hcard] at hi; omega
  have hlabel:=virtualToken_label_in_block hb r η v 0 _ hR i hi hbefore he
  exact ⟨i,by rwa [hcard] at hi,by simpa [virtualRun,LabeledMachine.streamRun,LabeledMachine.afterHistory,streamHistory,LabeledMachine.start,LabelLedger.initial] using hlabel⟩

def forestOpen (b k : ℕ) (η : Address ⊕ ℕ→Bool) (a : Address) : Prop :=
  ∃ i<VacancyMachine.initialCount b k,∃ w : Address,
    a=i::w ∧ abstractOpen (b^(k+1)) (virtualRootField η i) w

theorem virtualToken_label_open (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (v : VirtualToken hb r η) : forestOpen b k η (virtualTokenLabel v) := by
  let ω:=virtualPhysicalField hb r η
  have h (n : ℕ) : ∀ v : VirtualToken hb r η,v.val=n→forestOpen b k η (virtualTokenLabel v) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      rcases actualToken_born_or_initial hb r ω v with hinit|⟨e,he⟩
      · obtain ⟨i,hi,hlabel⟩:=initial_label_exact hb r η v hinit
        have hbit:=virtualTokenLabel_bit hb r η v
        refine ⟨i,hi,[],hlabel,by simp [abstractOpen,virtualRootField,hlabel] at hbit ⊢; exact hbit⟩
      · have hlt:=actualChild_later hb r ω e
        rw [he,hv] at hlt
        obtain ⟨i,hi,a,ha,hop⟩:=ih e.val.1.val hlt e.val.1 rfl
        obtain ⟨j,hj,hlabel⟩:=virtualChild_label_exact hb r η e
        rw [he,ha] at hlabel
        refine ⟨i,hi,a++[j],hlabel,?_⟩
        apply (abstractOpen_child_iff _ _ _ _).mpr
        refine ⟨hop,hj,?_⟩
        have hbit:=virtualTokenLabel_bit hb r η v
        rw [hlabel] at hbit
        exact hbit
  exact h v.val v rfl

theorem virtualToken_of_forestOpen (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    {a : Address} (h : forestOpen b k η a) :
    ∃ v : VirtualToken hb r η,virtualTokenLabel v=a := by
  obtain ⟨i,hi,w,rfl,hop⟩:=h
  induction w using List.reverseRecOn with
  | nil =>
    exact initial_label_exists hb r η i hi (hop.2 0 (by simp))
  | append_singleton w j ih =>
    obtain ⟨hw,hj,hbit⟩ := (abstractOpen_child_iff _ _ _ _).mp hop
    obtain ⟨v,hv⟩:=ih hw
    have he : η (Sum.inl (virtualTokenLabel v++[j]))=true := by rw [hv]; exact hbit
    obtain ⟨e,_,hlabel⟩:=virtualChild_label_exists hb r η v j hj he
    exact ⟨actualChild hb r _ e,by rw [hlabel,hv]; rfl⟩

#print axioms virtualToken_label_open
#print axioms virtualToken_of_forestOpen
end PushyBethe
