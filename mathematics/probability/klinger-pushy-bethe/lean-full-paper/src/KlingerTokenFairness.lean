import KlingerPhysicalExtinction

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

def activeAt (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) (n : ℕ) : Prop :=
  (physicalSearchRun hb r.toPolicy ω n).tokens.Nonempty

def consumedToken (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : activeAt hb r ω n) : Address :=
  let S := physicalSearchRun hb r.toPolicy ω n
  r.terminal (S.eligibleChoice h) (S.available (S.eligibleChoice h))

def entryVertex (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : activeAt hb r ω n) : Address :=
  (physicalSearchRun hb r.toPolicy ω n).eligibleChoice h

theorem consumedToken_mem (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : activeAt hb r ω n) :
    consumedToken hb r ω n h∈(physicalSearchRun hb r.toPolicy ω n).tokens := by
  let S:=physicalSearchRun hb r.toPolicy ω n
  have hx := (Finset.mem_filter.mp (S.eligibleChoice_mem h)).2
  exact (Finset.mem_inter.mp (r.toPolicy.legal S _ hx).1).1

theorem token_persists_until_consumed (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) (h : activeAt hb r ω n) {t : Address}
    (ht : t∈(physicalSearchRun hb r.toPolicy ω n).tokens)
    (hne : t≠consumedToken hb r ω n h) :
    t∈(physicalSearchRun hb r.toPolicy ω (n+1)).tokens := by
  rw [physicalSearchRun_step hb r.toPolicy ω n h]
  change t∈((physicalSearchRun hb r.toPolicy ω n).tokens.erase (consumedToken hb r ω n h)) ∪ _
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,ht⟩)

theorem token_eventually_consumed (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) {t : Address} (ht : t∈(physicalSearchRun hb r.toPolicy ω n).tokens) :
    ∃ m≥n,∃ h:activeAt hb r ω m,consumedToken hb r ω m h=t := by
  classical
  by_contra! hn
  have hmem (j : ℕ) : t∈(physicalSearchRun hb r.toPolicy ω (n+j)).tokens := by
    induction j with
    | zero => simpa using ht
    | succ j ih =>
      have h : activeAt hb r ω (n+j) := ⟨t,ih⟩
      exact token_persists_until_consumed hb r ω (n+j) h ih
        (Ne.symm (hn (n+j) (by omega) h))
  let hAct (j : ℕ) : activeAt hb r ω (n+j) := ⟨t,hmem j⟩
  let f (j : ℕ) := entryVertex hb r ω (n+j) (hAct j)
  have hfFront (j : ℕ) : f j∈(physicalSearchRun hb r.toPolicy ω (n+j)).geo.frontier :=
    (Finset.mem_filter.mp ((physicalSearchRun hb r.toPolicy ω (n+j)).eligibleChoice_mem (hAct j))).1
  have hfLen (j : ℕ) : (f j).length≤t.length := by
    let S:=physicalSearchRun hb r.toPolicy ω (n+j)
    obtain ⟨x,hx,htx⟩:=frontierRegion_mem.mp (S.live (hmem j))
    have he : x∈S.eligible := Finset.mem_filter.mpr ⟨hx,⟨t,Finset.mem_inter.mpr ⟨hmem j,htx⟩⟩⟩
    exact (S.eligibleChoice_min (hAct j) x he).trans (addressPrefix_length (descBall_prefix htx))
  have hfVisit (j : ℕ) : f j∈(physicalSearchRun hb r.toPolicy ω (n+j+1)).geo.visited := by
    rw [physicalRun_success_visited hb r.toPolicy ω _ (hAct j)]
    exact Finset.mem_insert_self _ _
  have hfNot (j : ℕ) : f j∉(physicalSearchRun hb r.toPolicy ω (n+j)).geo.visited :=
    (physicalSearchRun hb r.toPolicy ω _).geo.succeed_visited_fresh _ (hfFront j)
  have hfInj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hfNot j (he ▸ physicalRun_visited_mono hb r.toPolicy ω (by omega) (hfVisit i)))
    · exact h
    · exact False.elim (hfNot i (he.symm ▸ physicalRun_visited_mono hb r.toPolicy ω (by omega) (hfVisit j)))
  have hfBall (j : ℕ) : f j∈descBall (b+1) [] t.length := by
    refine descBall_mem.mpr ⟨f j,hfLen j,?_,by simp⟩
    exact (physicalSearchRun_geometry hb r.toPolicy ω _).2.2.2 _ (hfFront j)
  let g : ℕ→{x // x∈descBall (b+1) [] t.length} := fun j=>⟨f j,hfBall j⟩
  letI : Finite ℕ := Finite.of_injective g (fun i j he=>hfInj (congrArg Subtype.val he))
  exact (inferInstance : Infinite ℕ).false

#print axioms consumedToken_mem
#print axioms token_eventually_consumed
end PushyBethe
