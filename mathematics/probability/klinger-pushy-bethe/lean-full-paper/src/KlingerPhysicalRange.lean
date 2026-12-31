import KlingerPhysicalBlock

noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace PushyBethe
variable {b k : ℕ}

theorem readBlock_live_before (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (R : ReadBlock b k) (n : ℕ) (h : n<R.remaining.card) :
    (physicalAdvance hb p ω (.reading R) n).live := by
  induction n generalizing R with
  | zero => trivial
  | succ n ih =>
    rw [physicalAdvance_succ]
    simp only [readStep,VacancyMachine.next,VacancyMachine.step]
    have hp : R.rest.Nonempty := Finset.card_pos.mp (by rw [R.rest_card]; omega)
    rw [dif_pos hp]
    exact ih _ (by change n<R.rest.card; rw [R.rest_card]; omega)

theorem physicalMicro_block_boundary (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (m : ℕ) (h : ∀ j<m,(physicalSearchRun hb p ω j).tokens.Nonempty) :
    physicalMicro hb p ω (VacancyMachine.initialCount b k+b^(k+1)*m) =
      VacancyMachine.finish hb p (physicalSearchRun hb p ω m) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,add_zero,physicalMicro_eq_advance]
    change physicalAdvance hb p ω (.reading (ReadBlock.start (initialBlock b k))) _=_
    rw [show VacancyMachine.initialCount b k=(initialBlock b k).sites.card by
      exact (root_region_card b k).symm]
    exact block_complete_after hb p ω _
  | succ m ih =>
    have hh := ih (fun j hj=>h j (by omega))
    have hm := h m (by omega)
    rw [show VacancyMachine.initialCount b k+b^(k+1)*(m+1)=
         (VacancyMachine.initialCount b k+b^(k+1)*m)+b^(k+1) by ring,
       physicalMicro_eq_advance,physicalAdvance_add,←physicalMicro_eq_advance,hh]
    rw [VacancyMachine.finish,dif_pos hm]
    rw [←SearchState.nextBlock_count _ hb p hm,block_complete_after,
      physicalSearchRun_step hb p ω m hm]

theorem physicalMicro_live_before_boundary (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (m : ℕ)
    (h : ∀ j<m,(physicalSearchRun hb p ω j).tokens.Nonempty) :
    ∀ n<VacancyMachine.initialCount b k+b^(k+1)*m,(physicalMicro hb p ω n).live := by
  induction m with
  | zero =>
    intro n hn
    rw [physicalMicro_eq_advance]
    apply readBlock_live_before
    change n<(frontierRegion b k (rootFrontier b)).card
    rw [root_region_card]
    simpa [VacancyMachine.initialCount] using hn
  | succ m ih =>
    intro n hn
    let N:=VacancyMachine.initialCount b k+b^(k+1)*m
    by_cases hlt : n<N
    · exact ih (fun j hj=>h j (by omega)) n hlt
    · have hm := h m (by omega)
      have hn' : n-N<b^(k+1) := by
        have hneq : VacancyMachine.initialCount b k+b^(k+1)*(m+1)=N+b^(k+1) := by dsimp [N]; ring
        rw [hneq] at hn; omega
      have hnEq : n=N+(n-N) := by omega
      rw [hnEq,physicalMicro_eq_advance,physicalAdvance_add,←physicalMicro_eq_advance]
      rw [physicalMicro_block_boundary hb p ω m (fun j hj=>h j (by omega)),
          VacancyMachine.finish,dif_pos hm]
      apply readBlock_live_before
      change n-N<((physicalSearchRun hb p ω m).nextBlock hb p hm).sites.card
      rwa [SearchState.nextBlock_count]

def physicalSearchStop (hb : 0<b) (p : RoutePolicy b k) (m : ℕ) :
    Set (Address ⊕ ℕ→Bool) :=
  {ω | (physicalSearchRun hb p ω m).tokens=∅ ∧
     ∀ j<m,(physicalSearchRun hb p ω j).tokens.Nonempty}

theorem physicalSearchStop_iff (hb : 0<b) (p : RoutePolicy b k) (m : ℕ)
    (ω : Address ⊕ ℕ→Bool) :
    ω∈physicalSearchStop hb p m ↔
      exposureStream (VacancyMachine.machineExposure hb p) ω ∈
        VacancyMachine.machineFirstStop hb p (VacancyMachine.initialCount b k+b^(k+1)*m) := by
  constructor
  · intro h
    constructor
    · rw [←physicalMicro_eq_stream,physicalMicro_block_boundary hb p ω m h.2]
      have hn : ¬(physicalSearchRun hb p ω m).tokens.Nonempty := by rw [h.1]; simp
      rw [VacancyMachine.finish,dif_neg hn]
      exact id
    · intro j hj
      rw [←physicalMicro_eq_stream]
      exact physicalMicro_live_before_boundary hb p ω m h.2 j hj
  · intro h
    have hprior : ∀ j<m,(physicalSearchRun hb p ω j).tokens.Nonempty := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have hh : ∀ i<j,(physicalSearchRun hb p ω i).tokens.Nonempty := fun i hi=>ih i hi (by omega)
        have hD : 0<b^(k+1) := by positivity
        have hlt : VacancyMachine.initialCount b k+b^(k+1)*j <
            VacancyMachine.initialCount b k+b^(k+1)*m := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj hD) _
        have hLive := h.2 _ hlt
        rw [←physicalMicro_eq_stream,physicalMicro_block_boundary hb p ω j hh] at hLive
        by_contra hn
        rw [VacancyMachine.finish,dif_neg hn] at hLive
        exact hLive
    refine ⟨?_,hprior⟩
    have hStop := h.1
    rw [←physicalMicro_eq_stream,physicalMicro_block_boundary hb p ω m hprior] at hStop
    by_contra hn
    have hp' : (physicalSearchRun hb p ω m).tokens.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
    rw [VacancyMachine.finish,dif_pos hp'] at hStop
    exact hStop trivial

theorem physical_search_stop_probability (hb : 0<b) (policy : RoutePolicy b k)
    (p : ℝ≥0) (hp : p≤1) (m : ℕ) :
    let D := b^(k+1)
    let C := VacancyMachine.initialCount b k
    (siteVacancyLaw (Address ⊕ ℕ) p hp (physicalSearchStop hb policy m)).toReal =
       (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(C+(D-1)*m) := by
  have he : physicalSearchStop hb policy m =
    (exposureStream (VacancyMachine.machineExposure hb policy)) ⁻¹'
        VacancyMachine.machineFirstStop hb policy (VacancyMachine.initialCount b k+b^(k+1)*m) := by
    ext ω; exact physicalSearchStop_iff hb policy m ω
  rw [he]
  exact VacancyMachine.machine_actual_first_stop_probability hb policy p hp m

#print axioms physicalMicro_block_boundary
#print axioms physicalMicro_live_before_boundary
#print axioms physicalSearchStop_iff
#print axioms physical_search_stop_probability
end PushyBethe
