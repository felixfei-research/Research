import KlingerRate
import PushyBetheActualConsumptionGeometry

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

abbrev ActualToken (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :=
  {n : ℕ // activeAt hb r ω n}

def ActualToken.site {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : Address := consumedToken hb r ω v.val v.property

def ActualToken.vertex {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : Address := entryVertex hb r ω v.val v.property

theorem consumed_mono (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    {m n : ℕ} (h : m≤n) : physicalConsumed hb r.toPolicy ω m⊆physicalConsumed hb r.toPolicy ω n := by
  induction n with
  | zero =>
    have he:m=0:=by omega
    subst m
    exact Finset.Subset.rfl
  | succ n ih =>
    rcases lt_or_eq_of_le h with hl|rfl
    · refine (ih (by omega)).trans ?_
      simp only [physicalConsumed]
      split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    · exact Finset.Subset.rfl

theorem ActualToken.site_mem_used {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : v.site∈physicalConsumed hb r.toPolicy ω (v.val+1) := by
  simp only [physicalConsumed]
  rw [dif_pos (show (physicalSearchRun hb r.toPolicy ω v.val).tokens.Nonempty from v.property)]
  exact Finset.mem_insert_self _ _

theorem actualToken_site_inj (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Function.Injective (ActualToken.site (hb:=hb) (r:=r) (ω:=ω)) := by
  intro u v h
  apply Subtype.ext
  rcases lt_trichotomy u.val v.val with hl|he|hl
  · have hm := consumed_mono hb r ω (by omega : u.val+1≤v.val) u.site_mem_used
    rw [h] at hm
    exact False.elim (physicalRun_consumed_fresh hb r.toPolicy ω v.val v.property hm)
  · exact he
  · have hm := consumed_mono hb r ω (by omega : v.val+1≤u.val) v.site_mem_used
    rw [←h] at hm
    exact False.elim (physicalRun_consumed_fresh hb r.toPolicy ω u.val u.property hm)

theorem ActualToken.vertex_mem_visited {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : v.vertex∈(physicalSearchRun hb r.toPolicy ω (v.val+1)).geo.visited := by
  rw [physicalRun_success_visited hb r.toPolicy ω _ v.property]
  exact Finset.mem_insert_self _ _

theorem ActualToken.vertex_not_visited {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : v.vertex∉(physicalSearchRun hb r.toPolicy ω v.val).geo.visited :=
  (physicalSearchRun hb r.toPolicy ω _).geo.succeed_visited_fresh _
    (Finset.mem_filter.mp ((physicalSearchRun hb r.toPolicy ω _).eligibleChoice_mem v.property)).1

theorem actualToken_vertex_inj (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Function.Injective (ActualToken.vertex (hb:=hb) (r:=r) (ω:=ω)) := by
  intro u v h
  apply Subtype.ext
  rcases lt_trichotomy u.val v.val with hl|he|hl
  · exact False.elim (v.vertex_not_visited (h ▸ physicalRun_visited_mono hb r.toPolicy ω
      (by omega : u.val+1≤v.val) u.vertex_mem_visited))
  · exact he
  · exact False.elim (u.vertex_not_visited (h.symm ▸ physicalRun_visited_mono hb r.toPolicy ω
      (by omega : v.val+1≤u.val) v.vertex_mem_visited))

theorem ActualToken.site_in_ball {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : v.site∈descBall b v.vertex k := by
  let S:=physicalSearchRun hb r.toPolicy ω v.val
  have hx := (Finset.mem_filter.mp (S.eligibleChoice_mem v.property)).2
  exact (Finset.mem_inter.mp (r.toPolicy.legal S _ hx).1).2

theorem ActualToken.birth_mem_layer {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) (s : BirthSlot b k) : v.vertex++slotWord s ∈ descLayer b v.vertex (k+1) := by
  refine descLayer_mem.mpr ⟨slotWord s,by simp [slotWord],?_,rfl⟩
  intro j hj
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
  exact (s i).isLt

theorem ActualToken.born_live {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) (s : BirthSlot b k) (h : ω (Sum.inl (v.vertex++slotWord s))=true) :
    v.vertex++slotWord s ∈ (physicalSearchRun hb r.toPolicy ω (v.val+1)).tokens := by
  rw [physicalSearchRun_step hb r.toPolicy ω _ v.property]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨v.birth_mem_layer s,h⟩)

def actualBornSet (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Set (ActualToken hb r ω × BirthSlot b k) :=
  {e | ω (Sum.inl (e.1.vertex++slotWord e.2))=true}

def actualChild (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (e : {e // e∈actualBornSet hb r ω}) : ActualToken hb r ω := by
  let h := token_eventually_consumed hb r ω (e.val.1.val+1) (e.val.1.born_live e.val.2 e.property)
  exact ⟨Classical.choose h,Classical.choose (Classical.choose_spec h).2⟩

theorem actualChild_later (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (e : {e // e∈actualBornSet hb r ω}) : e.val.1.val<(actualChild hb r ω e).val := by
  unfold actualChild
  have hh:=(Classical.choose_spec (token_eventually_consumed hb r ω (e.val.1.val+1)
      (e.val.1.born_live e.val.2 e.property))).1
  exact hh

theorem actualChild_site (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (e : {e // e∈actualBornSet hb r ω}) :
    (actualChild hb r ω e).site=e.val.1.vertex++slotWord e.val.2 := by
  unfold actualChild ActualToken.site
  exact Classical.choose_spec (Classical.choose_spec (token_eventually_consumed hb r ω (e.val.1.val+1)
      (e.val.1.born_live e.val.2 e.property))).2

#print axioms actualToken_site_inj
#print axioms actualToken_vertex_inj
#print axioms actualChild_site
end PushyBethe
