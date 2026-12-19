import BoseManyBondWords

noncomputable section
namespace BoseTransfer

def chronologicalEvent (a b : Event) : Prop := a.time < b.time

def chronologicalLattice {E : Type*} (a b : LatticeEvent E) : Prop := a.time < b.time

theorem joined_time_eq (a b : BondHistory) (p : Equiv.Perm (Fin (a.1.1+b.1.1)))
    (k : Fin (a.1.1+b.1.1)) :
    (match (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p k) with
    | .inl i => (⟨a.2 i,true,a.1.2 i⟩ : Event)
    | .inr j => ⟨b.2 j,false,b.1.2 j⟩).time = joinTimes a b (p k) := by
  unfold joinTimes
  simp only [Function.comp_apply]
  split <;> rename_i h <;> simp [h]

theorem joined_pairwise (a b : BondHistory) (h : Function.Injective (joinTimes a b)) :
    (joinEventsOn a b (Tuple.sort (joinTimes a b))).Pairwise chronologicalEvent := by
  unfold joinEventsOn
  rw [List.pairwise_ofFn]
  intro i j hij
  unfold chronologicalEvent
  have hh : joinTimes a b (Tuple.sort (joinTimes a b) i) <
      joinTimes a b (Tuple.sort (joinTimes a b) j) :=
    lt_of_le_of_ne (Tuple.monotone_sort (joinTimes a b) hij.le)
      (fun he => hij.ne ((Tuple.sort (joinTimes a b)).injective (h he)))
  let p := Tuple.sort (joinTimes a b)
  change Sum.elim a.2 b.2 (finSumFinEquiv.symm (p i)) <
    Sum.elim a.2 b.2 (finSumFinEquiv.symm (p j)) at hh
  cases hi : (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p i) <;>
    cases hj : (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p j) <;>
      simp only [hi,hj,Sum.elim_inl,Sum.elim_inr] at hh <;>
      simpa only [show Tuple.sort (joinTimes a b) = p from rfl,hi,hj] using hh

theorem filtered_pairwise {E : Type*} {L : ℕ} (σ : PhysicalEndpoints E L)
    (x : Fin L) (es : List (LatticeEvent E)) (h : es.Pairwise chronologicalLattice) :
    (es.filterMap (latticeEventAt σ x)).Pairwise chronologicalEvent := by
  rw [List.pairwise_filterMap]
  apply h.imp
  intro a b hab aa haa bb hbb
  have ht (e : LatticeEvent E) (y : Event) (he : latticeEventAt σ x e = some y) :
      y.time = e.time := by
    unfold latticeEventAt at he
    split at he
    · cases he; rfl
    · split at he
      · cases he; rfl
      · contradiction
  unfold chronologicalEvent
  rw [ht _ _ haa, ht _ _ hbb]
  exact hab

theorem chronological_eq_of_same_events {s t : List Event}
    (hs : s.Pairwise chronologicalEvent) (ht : t.Pairwise chronologicalEvent)
    (hm : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  have hn (l : List Event) (hl : l.Pairwise chronologicalEvent) : l.Nodup := by
    apply hl.imp
    intro a b h he
    subst b
    exact (lt_irrefl a.time) h
  exact List.Perm.eq_of_sorted (by
    intro a b _ _ hab hba
    exact False.elim (lt_asymm hab hba)) hs ht
    ((List.perm_ext_iff_of_nodup (hn s hs) (hn t ht)).mpr hm)

theorem joined_membership (a b : BondHistory) (p : Equiv.Perm (Fin (a.1.1+b.1.1)))
    (e : Event) :
    e ∈ joinEventsOn a b p ↔
      (∃ i : Fin a.1.1, e = ⟨a.2 i,true,a.1.2 i⟩) ∨
      (∃ i : Fin b.1.1, e = ⟨b.2 i,false,b.1.2 i⟩) := by
  let g : Fin a.1.1 ⊕ Fin b.1.1 → Event :=
    Sum.elim (fun i => ⟨a.2 i,true,a.1.2 i⟩) (fun i => ⟨b.2 i,false,b.1.2 i⟩)
  let q := p.trans (finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm
  have hf : joinEventsOn a b p = List.ofFn (fun k => g (q k)) := by
    unfold joinEventsOn
    apply congrArg List.ofFn
    funext k
    change _ = g ((finSumFinEquiv : Fin a.1.1 ⊕ Fin b.1.1 ≃ Fin (a.1.1+b.1.1)).symm (p k))
    split <;> rename_i h <;> simp [h,g]
  rw [hf]
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    cases hq : q i with
    | inl j => exact Or.inl ⟨j, by simpa [g,hq] using hi.symm⟩
    | inr j => exact Or.inr ⟨j, by simpa [g,hq] using hi.symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨q.symm (.inl j), by rw [q.apply_symm_apply]; rfl⟩
    · exact ⟨q.symm (.inr j), by rw [q.apply_symm_apply]; rfl⟩

theorem indexed_incident_exact {E : Type*} {L n : ℕ} (σ : PhysicalEndpoints E L)
    (x : Fin L) (d : Fin n → LatticeEvent E)
    (hs : StrictMono fun k => (d k).time)
    (a b : BondHistory) (ia : Fin a.1.1 → Fin n) (ib : Fin b.1.1 → Fin n)
    (ha : ∀ i, latticeEventAt σ x (d (ia i)) = some ⟨a.2 i,true,a.1.2 i⟩)
    (hb : ∀ j, latticeEventAt σ x (d (ib j)) = some ⟨b.2 j,false,b.1.2 j⟩)
    (hc : ∀ k e, latticeEventAt σ x (d k) = some e →
          (∃ i, k = ia i) ∨ (∃ j, k = ib j))
    (ht : Function.Injective (joinTimes a b)) :
    (List.ofFn d).filterMap (latticeEventAt σ x) =
      joinEventsOn a b (Tuple.sort (joinTimes a b)) := by
  apply chronological_eq_of_same_events
  · apply filtered_pairwise
    rw [List.pairwise_ofFn]
    exact fun _ _ hij => hs hij
  · exact joined_pairwise a b ht
  · intro e
    rw [joined_membership, List.mem_filterMap]
    constructor
    · rintro ⟨f,hf,he⟩
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
      rcases hc k e he with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact Or.inl ⟨j, Option.some.inj (he.symm.trans (ha j))⟩
      · exact Or.inr ⟨j, Option.some.inj (he.symm.trans (hb j))⟩
    · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨d (ia j), List.mem_ofFn.mpr ⟨ia j,rfl⟩, ha j⟩
      · exact ⟨d (ib j), List.mem_ofFn.mpr ⟨ib j,rfl⟩, hb j⟩

#print axioms indexed_incident_exact
#print axioms joined_membership
#print axioms filtered_pairwise
end BoseTransfer

namespace BoseTransfer

def indexedPhysicalEvents {E : Type*} {n : ℕ} (H : E → BondHistory)
    (g : (Σ e, Fin (H e).1.1) ≃ Fin n) (k : Fin n) : LatticeEvent E :=
  let i := g.symm k
  ⟨(H i.1).2 i.2, i.1, (H i.1).1.2 i.2⟩

theorem indexedPhysicalEvents_at {E : Type*} {n : ℕ} (H : E → BondHistory)
    (g : (Σ e, Fin (H e).1.1) ≃ Fin n) (e : E) (i : Fin (H e).1.1) :
    indexedPhysicalEvents H g (g ⟨e,i⟩) = ⟨(H e).2 i,e,(H e).1.2 i⟩ := by
  unfold indexedPhysicalEvents
  rw [g.symm_apply_apply] 

theorem indexed_physical_degree_two {E : Type*} {L n : ℕ} (σ : PhysicalEndpoints E L)
    (H : E → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (x : Fin L) (inEdge outEdge : E)
    (hi : ∀ e, σ.right e = x ↔ e = inEdge)
    (ho : ∀ e, σ.left e = x ↔ e = outEdge)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time) :
    (List.ofFn (indexedPhysicalEvents H g)).filterMap (latticeEventAt σ x) =
        joinEventsOn (H inEdge) (H outEdge) (Tuple.sort (joinTimes (H inEdge) (H outEdge))) ∧
      Function.Injective (joinTimes (H inEdge) (H outEdge)) := by
  have hix : σ.right inEdge = x := (hi _).mpr rfl
  have hox : σ.left outEdge = x := (ho _).mpr rfl
  have hino : inEdge ≠ outEdge := by
    intro he
    subst outEdge
    exact σ.distinct _ (hox.trans hix.symm)
  let u : Fin (H inEdge).1.1 ⊕ Fin (H outEdge).1.1 → Σ e, Fin (H e).1.1 :=
    Sum.elim (fun i => ⟨inEdge,i⟩) (fun i => ⟨outEdge,i⟩)
  have hu : Function.Injective u := by
    intro a b hab
    cases a <;> cases b
    · congr 1
      simpa [u] using hab
    · exact (hino (congrArg Sigma.fst hab)).elim
    · exact (hino (congrArg Sigma.fst hab).symm).elim
    · congr 1
      simpa [u] using hab
  have ht : Function.Injective (joinTimes (H inEdge) (H outEdge)) := by
    have hfun : joinTimes (H inEdge) (H outEdge) = (fun k => (indexedPhysicalEvents H g k).time) ∘
        g ∘ u ∘ finSumFinEquiv.symm := by
      funext k
      unfold joinTimes
      simp only [Function.comp_apply]
      rcases h : finSumFinEquiv.symm k with i | j
      · simp only [u, Sum.elim_inl, indexedPhysicalEvents_at]
      · simp only [u, Sum.elim_inr, indexedPhysicalEvents_at]
    rw [hfun]
    exact hs.injective.comp (g.injective.comp (hu.comp finSumFinEquiv.symm.injective))
  refine ⟨indexed_incident_exact σ x _ hs _ _ (fun i => g ⟨inEdge,i⟩)
    (fun j => g ⟨outEdge,j⟩) ?_ ?_ ?_ ht,ht⟩
  · intro i
    rw [indexedPhysicalEvents_at]
    have hno : ¬ x = σ.left inEdge := fun h => σ.distinct _ (h.symm.trans hix.symm)
    simp [latticeEventAt,hno,hix]
  · intro j
    rw [indexedPhysicalEvents_at]
    simp [latticeEventAt,hox]
  · intro k e he
    cases hidx : g.symm k with
    | mk edge i =>
      have hk : g ⟨edge,i⟩ = k := by
        have hh := g.apply_symm_apply k
        simpa only [hidx] using hh
      rw [← hk, indexedPhysicalEvents_at] at he
      unfold latticeEventAt at he
      split at he
      · rename_i hx
        have h := (ho edge).mp hx.symm
        subst edge
        exact Or.inr ⟨i,hk.symm⟩
      · split at he
        · rename_i hx
          have h := (hi edge).mp hx.symm
          subst edge
          exact Or.inl ⟨i,hk.symm⟩
        · contradiction

#print axioms indexed_physical_degree_two
end BoseTransfer
