import KlingerBreadthComplete

noncomputable section
namespace PushyBethe

theorem descBall_between {b k : ℕ} {x t y : Address} (ht : t∈descBall b x k)
    (hxy : addressPrefix x y) (hyt : addressPrefix y t) : y∈descBall b x k := by
  obtain ⟨w,hw,hb,he⟩:=descBall_mem.mp ht
  obtain ⟨u,hu⟩:=hxy
  obtain ⟨v,hv⟩:=hyt
  have hh : w=u++v := List.append_cancel_left (by calc
    x++w=t := he.symm
    _=y++v := hv
    _=(x++u)++v := by rw [hu]
    _=x++(u++v) := by simp [List.append_assoc])
  refine descBall_mem.mpr ⟨u,?_,?_,hu⟩
  · rw [hh,List.length_append] at hw; omega
  · intro j hj; apply hb j; rw [hh]; exact List.mem_append_left v hj

/-- Local deterministic choice after fixing the independent route seed at
each vertex. A terminal chain is valid precisely when every preceding vertex
of its path is occupied. The choices see only the current lookahead. -/
structure LocalRoute (b k : ℕ) where
  terminal : Address → Finset Address → Address
  legal : ∀ (x : Address) (A : Finset Address), A.Nonempty →
    A⊆descBall b x k → terminal x A∈A ∧
      ∀ y, addressPrefix x y → addressPrefix y (terminal x A) →
        y≠terminal x A → y∉A

def canonicalLocalRoute (b k : ℕ) : LocalRoute b k := by
  classical
  let t (x : Address) (A : Finset Address) : Address :=
    if h:A.Nonempty then Classical.choose (Finset.exists_min_image A List.length h) else x
  refine ⟨t,?_⟩
  intro x A h hs
  dsimp [t]
  rw [dif_pos h]
  let a := Classical.choose (Finset.exists_min_image A List.length h)
  have ha := Classical.choose_spec (Finset.exists_min_image A List.length h)
  refine ⟨ha.1,?_⟩
  intro y hxy hya hyne hy
  have hh := ha.2 y hy
  have hl:=addressPrefix_length hya
  exact hyne (addressPrefix_length_eq hya (by omega))

def LocalRoute.toPolicy {b k : ℕ} (r : LocalRoute b k) : RoutePolicy b k where
  select S x _ := r.terminal x (S.available x)
  legal := by
    intro S x h
    have hs : S.available x⊆descBall b x k := fun _ hz=>(Finset.mem_inter.mp hz).2
    have hh := r.legal x (S.available x) h hs
    refine ⟨hh.1,?_⟩
    intro y hxy hyt hne hy
    have hy' : y∈descBall b x k := descBall_between (hs hh.1) hxy hyt
    exact hh.2 y hxy hyt hne (Finset.mem_inter.mpr ⟨hy,hy'⟩)

def coneAvailable (b k : ℕ) (ω : Address ⊕ ℕ→Bool) (x : Address)
    (U : Finset Address) : Finset Address :=
  (descBall b x k).filter (fun a=>ω (Sum.inl a)=true ∧ a∉U)

theorem cone_available_eq {b k : ℕ} (ω : Address ⊕ ℕ→Bool) (S : SearchState b k)
    (U : Finset Address) (h : occupationInvariant ω S U) {x : Address}
    (hx : x∈S.geo.frontier) :
    S.available x=coneAvailable b k ω x U := by
  unfold SearchState.available coneAvailable
  rw [h.2]
  ext a
  simp only [Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨⟨hreg,hw,hn⟩,ha⟩; exact ⟨ha,hw,hn⟩
  · rintro ⟨ha,hw,hn⟩
    exact ⟨⟨frontierRegion_mem.mpr ⟨x,hx,ha⟩,hw,hn⟩,ha⟩

def pathStep {b k : ℕ} (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (x : Address) (U : Option (Finset Address)) : Option (Finset Address) := by
  classical
  exact U.bind fun u =>
    let A := coneAvailable b k ω x u
    if A.Nonempty then some (insert (r.terminal x A) u) else none

def pathUsed {b k : ℕ} (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (x : Address) : Option (Finset Address) :=
  List.reverseRecOn x (some ∅) (fun a j h=>pathStep r ω (a++[j]) h)

theorem pathUsed_nil {b k : ℕ} (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool) :
    pathUsed r ω []=some ∅ := by simp [pathUsed]

theorem pathUsed_child {b k : ℕ} (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (a : Address) (j : ℕ) :
    pathUsed r ω (a++[j])=pathStep r ω (a++[j]) (pathUsed r ω a) := by
  simp [pathUsed]

#print axioms descBall_between
#print axioms canonicalLocalRoute
#print axioms LocalRoute.toPolicy
#print axioms cone_available_eq
#print axioms pathUsed_child
end PushyBethe
