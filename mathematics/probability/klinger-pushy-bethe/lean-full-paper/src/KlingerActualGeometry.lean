import KlingerTokenGenealogy

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem rootedAddress_regular {x : Address} (hx : rootedAddress b x) : regularAddress b x := by
  intro i hi
  have he : x=x.take i++[x[i]]++x.drop (i+1) := by
    rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop]
  have h := hx (x.take i) x[i] (x.drop (i+1)) he
  have hlen : (x.take i).length=i := List.length_take_of_le hi.le
  have hnil : x.take i=[] ↔ i=0 := by rw [←List.length_eq_zero_iff,hlen]
  simpa only [hnil] using h

theorem ActualToken.vertex_rooted {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : rootedAddress b v.vertex :=
  physicalRun_rooted hb r ω (v.val+1) _ v.vertex_mem_visited

theorem ActualToken.vertex_nonroot {hb : 0<b} {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool}
    (v : ActualToken hb r ω) : v.vertex≠[] :=
  physicalRun_nonroot hb r ω (v.val+1) _ v.vertex_mem_visited

theorem actualChild_below (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (e : {e // e∈actualBornSet hb r ω}) :
    ∃ n : ℕ, 1≤n ∧ n≤k+1 ∧ (actualChild hb r ω e).vertex=e.val.1.vertex++(slotWord e.val.2).take n := by
  let v := e.val.1
  let w := actualChild hb r ω e
  have he : w.site=v.vertex++slotWord e.val.2 := actualChild_site hb r ω e
  have hv : addressPrefix v.vertex w.site := ⟨_,he⟩
  have hw : addressPrefix w.vertex w.site := descBall_prefix w.site_in_ball
  have hne : ¬addressPrefix w.vertex v.vertex := by
    intro h
    have hvw : v.vertex∈(physicalSearchRun hb r.toPolicy ω w.val).geo.visited :=
      physicalRun_visited_mono hb r.toPolicy ω (actualChild_later hb r ω e) v.vertex_mem_visited
    have hwv := (physicalSearchRun_geometry hb r.toPolicy ω w.val).2.1 v.vertex
      (Finset.mem_insert_of_mem hvw) w.vertex h
    rcases Finset.mem_insert.mp hwv with h0|hh
    · exact w.vertex_nonroot h0
    · exact w.vertex_not_visited hh
  have hp : addressPrefix v.vertex w.vertex := (addressPrefix_comparable hv hw).resolve_right hne
  obtain ⟨u,hu⟩ := hp
  have hpre : addressPrefix u (slotWord e.val.2) := by
    obtain ⟨z,hz⟩:=hw
    refine ⟨z,List.append_cancel_left (as:=v.vertex) ?_⟩
    rw [←List.append_assoc,←hu,←he,←hz]
  have hl : u.length≤k+1 := by simpa [slotWord] using addressPrefix_length hpre
  have hu0 : u≠[] := by
    intro h
    apply hne
    have heq : w.vertex=v.vertex := by simpa [h] using hu
    rw [heq]; exact addressPrefix_refl _
  exact ⟨u.length,List.length_pos_iff.mpr hu0,hl,by rw [addressPrefix_take hpre]; exact hu⟩

def actualGeometry (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Geometry (ActualToken hb r ω) b k where
  consumedAt := ActualToken.vertex
  consumedAt_inj := actualToken_vertex_inj hb r ω
  addressValid v := rootedAddress_regular v.vertex_rooted
  walkable := actualWalkable hb r.toPolicy ω
  prefixClosed := fun hx n=>actualWalkable_prefix hb r.toPolicy ω hx
    ⟨_,(List.take_append_drop n _).symm⟩
  consumedWalkable v := ⟨v.val+1,Finset.mem_insert_of_mem v.vertex_mem_visited⟩
  born := actualBornSet hb r ω
  child := actualChild hb r ω
  consumedBelow := actualChild_below hb r ω

#print axioms rootedAddress_regular
#print axioms actualChild_below
#print axioms actualGeometry
end PushyBethe
