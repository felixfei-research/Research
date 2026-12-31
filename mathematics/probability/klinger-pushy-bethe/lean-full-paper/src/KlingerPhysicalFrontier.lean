import KlingerPhysicalOccupation

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

namespace SearchGeometry

def boundaryChildren (G : SearchGeometry b k) : Finset Address :=
  rootFrontier b ∪ G.visited.biUnion (childAddress b)

def exactFrontier (G : SearchGeometry b k) : Prop :=
  G.frontier=G.boundaryChildren \ G.visited

def visitedWithRoot (G : SearchGeometry b k) : Finset Address := insert [] G.visited

def prefixClosed (G : SearchGeometry b k) : Prop :=
  ∀ a∈G.visitedWithRoot, ∀ x, addressPrefix x a → x∈G.visitedWithRoot

def boundedLetters (G : SearchGeometry b k) : Prop :=
  (∀ a∈G.visited, ∀ j∈a,j<b+1) ∧
  (∀ a∈G.frontier, ∀ j∈a,j<b+1)

theorem initial_exactFrontier (b k : ℕ) : (initialSearchGeometry b k).exactFrontier := by
  simp [exactFrontier,boundaryChildren,initialSearchGeometry]

theorem initial_prefixClosed (b k : ℕ) : (initialSearchGeometry b k).prefixClosed := by
  intro a ha x hx
  change a∈insert [] (∅:Finset Address) at ha
  have ha' : a=[] := by simpa using ha
  subst a
  have hl := addressPrefix_length hx
  have he : x=[] := by simpa using hl
  simp [he,visitedWithRoot,initialSearchGeometry]

theorem initial_boundedLetters (b k : ℕ) : (initialSearchGeometry b k).boundedLetters := by
  constructor
  · simp [initialSearchGeometry]
  · intro a ha j hj
    obtain ⟨i,hi,rfl⟩:=childAddress_mem.mp ha
    simpa using (show j<b+1 from by simp at hj; rwa [hj])

theorem succeed_boundaryChildren (G : SearchGeometry b k) (x : Address) (hx : x∈G.frontier) :
    (G.succeed x hx).boundaryChildren=G.boundaryChildren ∪ childAddress b x := by
  ext a
  simp [boundaryChildren,succeed,Finset.mem_biUnion,Finset.mem_union]
  aesop

theorem succeed_exactFrontier (G : SearchGeometry b k) (x : Address) (hx : x∈G.frontier)
    (h : G.exactFrontier) :
    (G.succeed x hx).exactFrontier := by
  unfold exactFrontier
  rw [G.succeed_boundaryChildren x hx]
  change expandFrontier b G.frontier x = (G.boundaryChildren ∪ childAddress b x) \ insert x G.visited
  have hn (a : Address) (ha : a∈childAddress b x) : a∉insert x G.visited := by
    intro h'
    rcases Finset.mem_insert.mp h' with he|hv
    · have hh := childAddress_length ha
      rw [he] at hh
      omega
    · exact G.not_below_visited x hx a hv (childAddress_prefix ha)
  ext a
  simp only [expandFrontier,Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_insert]
  rw [h,Finset.mem_sdiff]
  constructor
  · rintro (⟨hne,ha,hv⟩|ha)
    · exact ⟨Or.inl ha,by tauto⟩
    · exact ⟨Or.inr ha,by simpa using hn a ha⟩
  · rintro ⟨(ha|ha),hn'⟩
    · exact Or.inl ⟨by tauto,ha,by tauto⟩
    · exact Or.inr ha

theorem prefix_of_child_simple {a p : Address} {j : ℕ}
    (h : addressPrefix a (p++[j])) (ha : a≠p++[j]) : addressPrefix a p := by
  rcases addressPrefix_comparable h (show addressPrefix p (p++[j]) from ⟨[j],rfl⟩) with h'|h'
  · exact h'
  · have hl:=addressPrefix_length h'
    have hl2:=addressPrefix_length h
    simp at hl2
    have hn : a.length≠p.length+1 := by
      intro he
      exact ha (addressPrefix_length_eq h (by simpa using he))
    have he : p.length=a.length := by omega
    rw [addressPrefix_length_eq h' he]
    exact addressPrefix_refl _

theorem succeed_prefixClosed (G : SearchGeometry b k) (x : Address) (hx : x∈G.frontier)
    (hF : G.exactFrontier) (hP : G.prefixClosed) :
    (G.succeed x hx).prefixClosed := by
  have hxb : x∈G.boundaryChildren := (Finset.mem_sdiff.mp (hF ▸ hx)).1
  intro a ha q hqa
  change a∈insert [] (insert x G.visited) at ha
  change q∈insert [] (insert x G.visited)
  by_cases he : a=x
  · subst a
    by_cases he' : q=x
    · simp [he']
    · unfold boundaryChildren at hxb
      rcases Finset.mem_union.mp hxb with hr|hv
      · obtain ⟨j,hj,hxj⟩:=childAddress_mem.mp hr
        have hq : addressPrefix q [] := prefix_of_child_simple (hxj ▸ hqa) (hxj ▸ he')
        have hl := addressPrefix_length hq
        have heq : q=[] := by simpa using hl
        simp [heq]
      · obtain ⟨v,hv,hvx⟩:=Finset.mem_biUnion.mp hv
        obtain ⟨j,hj,hxj⟩:=childAddress_mem.mp hvx
        have hq : addressPrefix q v := prefix_of_child_simple (hxj ▸ hqa) (hxj ▸ he')
        have hh := hP v (Finset.mem_insert_of_mem hv) q hq
        simp [visitedWithRoot] at hh
        simp
        tauto
  · have ha' : a∈G.visitedWithRoot := by
      simp [visitedWithRoot] at ha ⊢
      tauto
    have hh:=hP a ha' q hqa
    simp [visitedWithRoot] at hh
    simp
    tauto

theorem succeed_boundedLetters (G : SearchGeometry b k) (x : Address) (hx : x∈G.frontier)
    (h : G.boundedLetters) : (G.succeed x hx).boundedLetters := by
  constructor
  · intro a ha
    change a∈insert x G.visited at ha
    rcases Finset.mem_insert.mp ha with he|ha
    · subst a; exact h.2 x hx
    · exact h.1 a ha
  · intro a ha j hj
    change a∈expandFrontier b G.frontier x at ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact h.2 a (Finset.mem_erase.mp ha).2 j hj
    · obtain ⟨c,hc,rfl⟩:=childAddress_mem.mp ha
      rcases List.mem_append.mp hj with hj|hj
      · exact h.2 x hx j hj
      · simp at hj; omega

end SearchGeometry

#print axioms SearchGeometry.succeed_exactFrontier
#print axioms SearchGeometry.succeed_prefixClosed
#print axioms SearchGeometry.succeed_boundedLetters
end PushyBethe
