import KlingerStreamRealization

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem physicalMicro_afterHistory (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (n : ℕ) :
    physicalMicro hb p ω n=VacancyMachine.afterHistory hb p
        (exposureHistory (VacancyMachine.machineExposure hb p) ω n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [physicalMicro,readStep,ih,exposureHistory,VacancyMachine.afterHistory_append]
    rfl

theorem physicalMicro_seen_agreement (hb : 0<b) (p : RoutePolicy b k)
    (ω ω' : Address ⊕ ℕ→Bool)
    (h : exposureStream (VacancyMachine.machineExposure hb p) ω =
      exposureStream (VacancyMachine.machineExposure hb p) ω') (n : ℕ) :
    ∀ a∈(physicalMicro hb p ω n).seen,ω a=ω' a := by
  induction n with
  | zero => simp [physicalMicro,VacancyMachine.start_seen_empty]
  | succ n ih =>
    intro a ha
    rw [physicalMicro,readStep,VacancyMachine.seen_step] at ha
    rcases ha with he|ha
    · have h1 := congrFun h n
      unfold exposureStream at h1
      change ω (VacancyMachine.afterHistory hb p (exposureHistory (VacancyMachine.machineExposure hb p) ω n)).next = ω' (VacancyMachine.afterHistory hb p (exposureHistory (VacancyMachine.machineExposure hb p) ω' n)).next at h1
      rw [←physicalMicro_afterHistory hb p ω n,←physicalMicro_afterHistory hb p ω' n] at h1
      have heq : physicalMicro hb p ω n=physicalMicro hb p ω' n := by
        rw [physicalMicro_eq_stream,physicalMicro_eq_stream,h]
      rw [←heq] at h1
      rwa [he]
    · exact ih a ha

theorem physicalRun_exposed_agreement (hb : 0<b) (p : RoutePolicy b k)
    (ω ω' : Address ⊕ ℕ→Bool)
    (h : exposureStream (VacancyMachine.machineExposure hb p) ω =
      exposureStream (VacancyMachine.machineExposure hb p) ω') (n : ℕ) :
    ∀ a∈(physicalSearchRun hb p ω n).geo.exposed,ω (Sum.inl a)=ω' (Sum.inl a) := by
  induction n with
  | zero =>
    have he := physicalMicro_block_boundary hb p ω 0 (by omega)
    intro a ha
    apply physicalMicro_seen_agreement hb p ω ω' h (VacancyMachine.initialCount b k+b^(k+1)*0)
    rw [he,VacancyMachine.finish_seen]
    exact ⟨a,ha,rfl⟩
  | succ n ih =>
    by_cases hLive : ∀ j<n+1,(physicalSearchRun hb p ω j).tokens.Nonempty
    · intro a ha
      apply physicalMicro_seen_agreement hb p ω ω' h (VacancyMachine.initialCount b k+b^(k+1)*(n+1))
      rw [physicalMicro_block_boundary hb p ω _ hLive,VacancyMachine.finish_seen]
      exact ⟨a,ha,rfl⟩
    · push_neg at hLive
      obtain ⟨j,hj,hj0⟩:=hLive
      have he : physicalSearchRun hb p ω (n+1)=physicalSearchRun hb p ω n := by
        rw [physicalRun_empty_stays hb p ω (by omega : j≤n+1) (Finset.not_nonempty_iff_eq_empty.mp hj0),
          physicalRun_empty_stays hb p ω (by omega : j≤n) (Finset.not_nonempty_iff_eq_empty.mp hj0)]
      rw [he]
      exact ih

theorem physicalBlockCommit_eq_of_agree (B : VacancyBlock b k) (ω ω' : Address ⊕ ℕ→Bool)
    (h : ∀ a∈B.sites,ω (Sum.inl a)=ω' (Sum.inl a)) :
    physicalBlockCommit B ω=physicalBlockCommit B ω' := by
  unfold physicalBlockCommit
  congr 1
  ext a
  simp only [Finset.mem_filter]
  by_cases ha:a∈B.sites
  · rw [h a ha]
  · simp [ha]

theorem physicalRun_stream_determined (hb : 0<b) (p : RoutePolicy b k)
    (ω ω' : Address ⊕ ℕ→Bool)
    (h : exposureStream (VacancyMachine.machineExposure hb p) ω =
      exposureStream (VacancyMachine.machineExposure hb p) ω') (n : ℕ) :
    physicalSearchRun hb p ω n=physicalSearchRun hb p ω' n := by
  induction n with
  | zero =>
    change physicalBlockCommit (initialBlock b k) ω=physicalBlockCommit (initialBlock b k) ω'
    apply physicalBlockCommit_eq_of_agree
    intro a ha
    exact physicalRun_exposed_agreement hb p ω ω' h 0 a (by simpa [physicalSearchRun,physicalBlockCommit,initialBlock,initialSearchGeometry,SearchGeometry.exposed] using ha)
  | succ n ih =>
    let S:=physicalSearchRun hb p ω n
    by_cases hn:S.tokens.Nonempty
    · have hn' : (physicalSearchRun hb p ω' n).tokens.Nonempty := ih ▸ hn
      rw [physicalSearchRun_step hb p ω n hn,physicalSearchRun_step hb p ω' n hn']
      have hB {A B : SearchState b k} (he:A=B) (ha:A.tokens.Nonempty) (hb':B.tokens.Nonempty) :
          A.nextBlock hb p ha=B.nextBlock hb p hb' := by subst B; rfl
      rw [←hB ih hn hn']
      apply physicalBlockCommit_eq_of_agree
      intro a ha
      have hh := physicalRun_exposed_agreement hb p ω ω' h (n+1)
      rw [physicalSearchRun_step hb p ω n hn] at hh
      apply hh
      rw [physicalBlockCommit,VacancyBlock.commit_exposed]
      exact Finset.mem_union_right _ ha
    · have hn' : ¬(physicalSearchRun hb p ω' n).tokens.Nonempty := ih ▸ hn
      rw [physicalRun_stop_stays hb p ω n (Finset.not_nonempty_iff_eq_empty.mp hn),
        physicalRun_stop_stays hb p ω' n (Finset.not_nonempty_iff_eq_empty.mp hn'),ih]

#print axioms physicalRun_stream_determined
end PushyBethe
