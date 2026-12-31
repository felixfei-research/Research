import KlingerGenealogyTree

noncomputable section
namespace PushyBethe

structure LabelLedger where
  live : Finset Address
  label : Address→Address
  seen : Finset Address
  expanded : Finset Address
  parent : Address
  index : ℕ
  inj : Set.InjOn label (live : Set Address)
  liveSeen : ∀ a∈live,label a∈seen
  liveNonroot : ∀ a∈live,label a≠[]
  liveUnexpanded : ∀ a∈live,label a∉expanded
  childrenExpanded : ∀ a j, a++[j]∈seen → a=[] ∨ a∈expanded
  futureFresh : ∀ j≥index,parent++[j]∉seen
  expandedSeen : expanded⊆seen
  parentExpanded : parent=[] ∨ parent∈expanded

namespace LabelLedger

def initial : LabelLedger where
  live := ∅
  label := fun _=>[]
  seen := ∅
  expanded := ∅
  parent := []
  index := 0
  inj := by simp [Set.InjOn]
  liveSeen := by simp
  liveNonroot := by simp
  liveUnexpanded := by simp
  childrenExpanded := by simp
  futureFresh := by simp
  expandedSeen := Finset.Subset.rfl
  parentExpanded := Or.inl rfl

def nextLabel (S : LabelLedger) : Address := S.parent++[S.index]

theorem nextFresh (S : LabelLedger) : S.nextLabel∉S.seen := S.futureFresh _ le_rfl

def read (S : LabelLedger) (a : Address) (ha : a∉S.live) (bit : Bool) : LabelLedger := by
  classical
  let L := S.nextLabel
  let U := if bit then insert a S.live else S.live
  let f := if bit then Function.update S.label a L else S.label
  refine ⟨U,f,insert L S.seen,S.expanded,S.parent,S.index+1,?_,?_,?_,?_,?_,?_,?_,S.parentExpanded⟩
  · intro x hx y hy he
    cases bit with
    | false => exact S.inj hx hy he
    | true =>
      change x∈insert a S.live at hx
      change y∈insert a S.live at hy
      rcases Finset.mem_insert.mp hx with hxa|hx <;> rcases Finset.mem_insert.mp hy with hya|hy
      · exact hxa.trans hya.symm
      · subst x
        exfalso
        have hn : y≠a := fun h=>ha (h ▸ hy)
        change Function.update S.label a L a=Function.update S.label a L y at he
        rw [Function.update_self,Function.update_of_ne hn] at he
        apply S.nextFresh
        change L∈S.seen
        rw [he]
        exact S.liveSeen y hy
      · subst y
        exfalso
        have hn : x≠a := fun h=>ha (h ▸ hx)
        change Function.update S.label a L x=Function.update S.label a L a at he
        rw [Function.update_self,Function.update_of_ne hn] at he
        apply S.nextFresh
        change L∈S.seen
        rw [←he]
        exact S.liveSeen x hx
      · have hnx : x≠a := fun h=>ha (h ▸ hx)
        have hny : y≠a := fun h=>ha (h ▸ hy)
        change Function.update S.label a L x=Function.update S.label a L y at he
        rw [Function.update_of_ne hnx,Function.update_of_ne hny] at he
        exact S.inj hx hy he
  · intro x hx
    cases bit with
    | false => exact Finset.mem_insert_of_mem (S.liveSeen x hx)
    | true =>
      change x∈insert a S.live at hx
      change Function.update S.label a L x∈insert L S.seen
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp
      · rw [Function.update_of_ne (show x≠a from fun h=>ha (h ▸ hx))]
        exact Finset.mem_insert_of_mem (S.liveSeen x hx)
  · intro x hx
    cases bit with
    | false => exact S.liveNonroot x hx
    | true =>
      change x∈insert a S.live at hx
      change Function.update S.label a L x≠[]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simp [L,nextLabel]
      · rw [Function.update_of_ne (show x≠a from fun h=>ha (h ▸ hx))]
        exact S.liveNonroot x hx
  · intro x hx
    cases bit with
    | false => exact S.liveUnexpanded x hx
    | true =>
      change x∈insert a S.live at hx
      change Function.update S.label a L x∉S.expanded
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rw [Function.update_self]
        exact fun h=>S.nextFresh (S.expandedSeen h)
      · rw [Function.update_of_ne (show x≠a from fun h=>ha (h ▸ hx))]
        exact S.liveUnexpanded x hx
  · intro x j hx
    rcases Finset.mem_insert.mp hx with he|hx
    · have hh : x=S.parent := by
        have he' : x++[j]=S.parent++[S.index] := he
        have hl:=congrArg List.length he'
        simp only [List.length_append,List.length_singleton] at hl
        have hl' : x.length=S.parent.length:=by omega
        have ht:=congrArg (List.take x.length) he'
        rw [List.take_left,hl',List.take_left] at ht
        exact ht
      rw [hh]
      exact S.parentExpanded
    · exact S.childrenExpanded x j hx
  · intro j hj he
    rcases Finset.mem_insert.mp he with he|he
    · have hh : j=S.index := by
        have hh := List.append_cancel_left (show S.parent++[j]=S.parent++[S.index] from he)
        simpa using hh
      omega
    · exact S.futureFresh j (by omega) he
  · exact S.expandedSeen.trans (Finset.subset_insert _ _)

def expand (S : LabelLedger) (a : Address) (ha : a∈S.live) : LabelLedger where
  live := S.live.erase a
  label := S.label
  seen := S.seen
  expanded := insert (S.label a) S.expanded
  parent := S.label a
  index := 0
  inj := S.inj.mono (by intro x hx; exact (Finset.mem_erase.mp hx).2)
  liveSeen := fun x hx=>S.liveSeen x (Finset.mem_erase.mp hx).2
  liveNonroot := fun x hx=>S.liveNonroot x (Finset.mem_erase.mp hx).2
  liveUnexpanded := by
    intro x hx he
    obtain ⟨hn,hx⟩:=Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp he with h|h
    · exact hn (S.inj hx ha h)
    · exact S.liveUnexpanded x hx h
  childrenExpanded := fun x j hx=>(S.childrenExpanded x j hx).imp id (Finset.mem_insert_of_mem)
  futureFresh := by
    intro j _ he
    rcases S.childrenExpanded (S.label a) j he with hh|hh
    · exact S.liveNonroot a ha hh
    · exact S.liveUnexpanded a ha hh
  expandedSeen := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact S.liveSeen a ha
    · exact S.expandedSeen hx
  parentExpanded := Or.inr (Finset.mem_insert_self _ _)

#print axioms read
#print axioms expand
end LabelLedger
end PushyBethe
