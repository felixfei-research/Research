import KlingerRunMonotone

noncomputable section
namespace PushyBethe
variable {b k : ℕ}

theorem physicalRun_eventually_eligible_visited (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (n : ℕ) {a : Address}
    (ha : a∈(physicalSearchRun hb p ω n).eligible) :
    ∃ m≥n, a∈(physicalSearchRun hb p ω m).geo.visited := by
  classical
  by_contra hn
  push_neg at hn
  have hElig (j : ℕ) : a∈(physicalSearchRun hb p ω (n+j)).eligible := by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      exact physicalRun_eligible_persists hb p ω (n+j) ih (hn (n+j+1) (by omega))
  have hLive (j : ℕ) : (physicalSearchRun hb p ω (n+j)).tokens.Nonempty :=
    (physicalSearchRun hb p ω (n+j)).eligible_nonempty_iff.mp ⟨a,hElig j⟩
  let f (j : ℕ) := (physicalSearchRun hb p ω (n+j)).eligibleChoice (hLive j)
  have hfFront (j : ℕ) : f j∈(physicalSearchRun hb p ω (n+j)).geo.frontier :=
    (Finset.mem_filter.mp ((physicalSearchRun hb p ω (n+j)).eligibleChoice_mem (hLive j))).1
  have hfBound (j : ℕ) : (f j).length≤a.length :=
    (physicalSearchRun hb p ω (n+j)).eligibleChoice_min (hLive j) a (hElig j)
  have hfVisit (j : ℕ) : f j∈(physicalSearchRun hb p ω (n+j+1)).geo.visited := by
    rw [physicalRun_success_visited hb p ω (n+j) (hLive j)]
    exact Finset.mem_insert_self _ _
  have hfNot (j : ℕ) : f j∉(physicalSearchRun hb p ω (n+j)).geo.visited :=
    (physicalSearchRun hb p ω (n+j)).geo.succeed_visited_fresh _ (hfFront j)
  have hfInj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exfalso
      have hh := physicalRun_visited_mono hb p ω (m:=n+i+1) (n:=n+j) (by omega) (hfVisit i)
      exact hfNot j (he ▸ hh)
    · exact h
    · exfalso
      have hh := physicalRun_visited_mono hb p ω (m:=n+j+1) (n:=n+i) (by omega) (hfVisit j)
      exact hfNot i (he.symm ▸ hh)
  have hfBall (j : ℕ) : f j∈descBall (b+1) [] a.length := by
    refine descBall_mem.mpr ⟨f j,hfBound j,?_,by simp⟩
    exact (physicalSearchRun_geometry hb p ω (n+j)).2.2.2 _ (hfFront j)
  let g : ℕ → {x // x∈descBall (b+1) [] a.length} := fun j=>⟨f j,hfBall j⟩
  have hg : Function.Injective g := fun i j he=>hfInj (congrArg Subtype.val he)
  letI : Finite ℕ := Finite.of_injective g hg
  exact (inferInstance : Infinite ℕ).false

def actualWalkable (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool) : Set Address :=
  {a | ∃ n, a∈(physicalSearchRun hb p ω n).geo.visitedWithRoot}

theorem actualWalkable_prefix (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    {a x : Address} (ha : a∈actualWalkable hb p ω) (h : addressPrefix x a) :
    x∈actualWalkable hb p ω := by
  obtain ⟨n,hn⟩:=ha
  exact ⟨n,(physicalSearchRun_geometry hb p ω n).2.1 a hn x h⟩

theorem actualWalkable_of_eligible (hb : 0<b) (p : RoutePolicy b k) (ω : Address ⊕ ℕ→Bool)
    (n : ℕ) {a : Address} (ha : a∈(physicalSearchRun hb p ω n).eligible) :
    a∈actualWalkable hb p ω := by
  obtain ⟨m,hm,hv⟩:=physicalRun_eventually_eligible_visited hb p ω n ha
  exact ⟨m,Finset.mem_insert_of_mem hv⟩

theorem actualWalkable_finite_on_stop (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (m : ℕ) (h : (physicalSearchRun hb p ω m).tokens=∅) :
    actualWalkable hb p ω = (↑(physicalSearchRun hb p ω m).geo.visitedWithRoot : Set Address) := by
  ext a
  constructor
  · rintro ⟨n,hn⟩
    rcases le_total n m with hnm|hmn
    · simp only [SearchGeometry.visitedWithRoot,Finset.mem_coe,Finset.mem_insert] at hn ⊢
      rcases hn with rfl|hn
      · exact Or.inl rfl
      · exact Or.inr (physicalRun_visited_mono hb p ω hnm hn)
    · rwa [physicalRun_empty_stays hb p ω hmn h] at hn
  · intro h; exact ⟨m,h⟩

theorem physicalRun_visited_card_active (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (m : ℕ)
    (h : ∀ j<m,(physicalSearchRun hb p ω j).tokens.Nonempty) :
    (physicalSearchRun hb p ω m).geo.visited.card=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [physicalRun_success_card hb p ω m (h m (by omega)),ih (fun j hj=>h j (by omega))]

theorem actualWalkable_infinite_no_stop (hb : 0<b) (p : RoutePolicy b k)
    (ω : Address ⊕ ℕ→Bool) (h : ∀ n,(physicalSearchRun hb p ω n).tokens.Nonempty) :
    (actualWalkable hb p ω).Infinite := by
  intro hfin
  let F := hfin.toFinset
  have hsub (n : ℕ) : (physicalSearchRun hb p ω n).geo.visited⊆F := by
    intro a ha
    exact hfin.mem_toFinset.mpr ⟨n,Finset.mem_insert_of_mem ha⟩
  have hh:=Finset.card_le_card (hsub (F.card+1))
  rw [physicalRun_visited_card_active hb p ω _ (fun j _=>h j)] at hh
  omega

#print axioms physicalRun_eventually_eligible_visited
#print axioms actualWalkable_prefix
#print axioms actualWalkable_finite_on_stop
#print axioms actualWalkable_infinite_no_stop
end PushyBethe
