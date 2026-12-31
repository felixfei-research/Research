import KlingerActualGeometry

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem slotWord_injective (b k : ℕ) : Function.Injective (slotWord (b:=b) (k:=k)) := by
  intro s t he
  funext i
  apply Fin.ext
  have h := congrArg (fun l : List ℕ=>l[i.val]?) he
  have hs : i.val<(slotWord s).length := by simpa only [slotWord,List.length_ofFn] using i.isLt
  have ht : i.val<(slotWord t).length := by simpa only [slotWord,List.length_ofFn] using i.isLt
  change (slotWord s)[i.val]?=(slotWord t)[i.val]? at h
  rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at h
  simpa only [slotWord,List.getElem_ofFn,Option.some.injEq] using h

theorem born_address_injective (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Function.Injective (fun e : ActualToken hb r ω × BirthSlot b k => e.1.vertex++slotWord e.2) := by
  intro u v h
  have hl:=congrArg List.length h
  simp only [List.length_append,slotWord,List.length_ofFn] at hl
  have hv : u.1.vertex=v.1.vertex := by
    have hh:=congrArg (List.take u.1.vertex.length) h
    have he : u.1.vertex.length=v.1.vertex.length:=by omega
    rw [List.take_left,he,List.take_left] at hh
    exact hh
  have he := actualToken_vertex_inj hb r ω hv
  apply Prod.ext he
  apply slotWord_injective b k
  change u.1.vertex++slotWord u.2=v.1.vertex++slotWord v.2 at h
  rw [hv] at h
  exact List.append_cancel_left h

theorem actualChild_injective (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    Function.Injective (actualChild hb r ω) := by
  intro e f h
  apply Subtype.ext
  apply born_address_injective hb r ω
  change e.val.1.vertex++slotWord e.val.2=f.val.1.vertex++slotWord f.val.2
  rw [←actualChild_site hb r ω e,←actualChild_site hb r ω f,h]

theorem slotWord_surj_layer {v t : Address} (ht : t∈descLayer b v (k+1)) :
    ∃ s : BirthSlot b k,t=v++slotWord s := by
  obtain ⟨w,hw,hb,he⟩:=descLayer_mem.mp ht
  let s : BirthSlot b k := fun i=>⟨w[i.val]'(by rw [hw]; exact i.isLt),hb _ (List.getElem_mem _)⟩
  refine ⟨s,?_⟩
  have hh : slotWord s=w := by
    apply List.ext_getElem
    · simp [slotWord,hw]
    · intro i hi1 hi2
      simp only [slotWord,List.getElem_ofFn,s]
  rw [hh]; exact he

theorem actualToken_born_or_initial (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (v : ActualToken hb r ω) :
    v.site∈frontierRegion b k (rootFrontier b) ∨ ∃ e, actualChild hb r ω e=v := by
  let S:=physicalSearchRun hb r.toPolicy ω v.val
  have htok:=consumedToken_mem hb r ω v.val v.property
  have hex := S.known (S.live htok)
  change v.site∈S.geo.exposed at hex
  rcases Finset.mem_union.mp hex with hi|hn
  · exact Or.inl hi
  · obtain ⟨a,ha,ht⟩:=Finset.mem_biUnion.mp hn
    have he : ∃ j, ∃ hj : activeAt hb r ω j, entryVertex hb r ω j hj=a := by
      have hh (n : ℕ) : a∈(physicalSearchRun hb r.toPolicy ω n).geo.visited →
          ∃ j,∃ hj : activeAt hb r ω j, entryVertex hb r ω j hj=a := by
        induction n with
        | zero => simp [physicalSearchRun,physicalBlockCommit,initialBlock,initialSearchGeometry]
        | succ n ih =>
          intro ha
          by_cases h:activeAt hb r ω n
          · rw [physicalRun_success_visited hb r.toPolicy ω n h] at ha
            rcases Finset.mem_insert.mp ha with hEq|ha
            · exact ⟨n,h,hEq.symm⟩
            · exact ih ha
          · apply ih
            simpa [physicalSearchRun,show ¬(physicalSearchRun hb r.toPolicy ω n).tokens.Nonempty from h] using ha
      exact hh _ ha
    obtain ⟨j,hj,rfl⟩:=he
    let u : ActualToken hb r ω := ⟨j,hj⟩
    have ht' : v.site∈descLayer b u.vertex (k+1) := ht
    obtain ⟨s,hs⟩:=slotWord_surj_layer ht'
    have hbit : ω (Sum.inl v.site)=true := by
      have hS := physicalRun_occupation hb r.toPolicy ω v.val
      change v.site∈S.tokens at htok
      rw [hS.2] at htok
      exact (Finset.mem_filter.mp htok).2.1
    let e : {e // e∈actualBornSet hb r ω} := ⟨(u,s),by change ω (Sum.inl (u.vertex++slotWord s))=true; rwa [←hs]⟩
    refine Or.inr ⟨e,?_⟩
    apply actualToken_site_inj hb r ω
    exact (actualChild_site hb r ω e).trans hs.symm

#print axioms actualChild_injective
#print axioms actualToken_born_or_initial
end PushyBethe
