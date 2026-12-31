import KlingerDynamicState

noncomputable section
open Classical
namespace PushyBethe
variable {b k : ℕ}

def treeAdjacent (b : ℕ) (x y : Address) : Prop :=
  y∈ActualWalkerState.children (b:=b) x ∨ x∈ActualWalkerState.children (b:=b) y

namespace ActualWalkerState
variable {r : LocalRoute b k} {ω : Address ⊕ ℕ→Bool} (S : ActualWalkerState r ω)

theorem parent_visited {x y : Address} (hx : x∈S.search.geo.visitedWithRoot)
    (h : x∈children (b:=b) y) : y∈S.search.geo.visitedWithRoot := by
  exact S.prefixClosed x hx y (childAddress_prefix h)

def feasible (y : Address) : Prop :=
  treeAdjacent b S.position y ∧
    (y∈S.search.geo.visitedWithRoot ∨
      y∈S.search.geo.frontier ∧ (S.search.available y).Nonempty)

theorem feasible_iff_static (hb : 0<b) (y : Address) :
    S.feasible y ↔ treeAdjacent b S.position y ∧ y∈actualWalkable hb r.toPolicy ω := by
  constructor
  · rintro ⟨hadj,hv|⟨hf,hn⟩⟩
    · exact ⟨hadj,S.visited_static hb hv⟩
    · by_cases hv : y∈S.search.geo.visitedWithRoot
      · exact ⟨hadj,S.visited_static hb hv⟩
      · rcases hadj with hchild|hparent
        · exact ⟨Or.inl hchild,(S.unvisited_child_available_iff hb S.atVisited hchild hv).mp hn⟩
        · exact False.elim (hv (S.parent_visited S.atVisited hparent))
  · rintro ⟨hadj,hstatic⟩
    refine ⟨hadj,?_⟩
    by_cases hv:y∈S.search.geo.visitedWithRoot
    · exact Or.inl hv
    · rcases hadj with hchild|hparent
      · exact Or.inr ⟨S.child_frontier S.atVisited hchild hv,
          (S.unvisited_child_available_iff hb S.atVisited hchild hv).mpr hstatic⟩
      · exact False.elim (hv (S.parent_visited S.atVisited hparent))

def tryStep (y : Address) : ActualWalkerState r ω := by
  classical
  exact if ha:treeAdjacent b S.position y then
    if hv:y∈S.search.geo.visitedWithRoot then S.revisit y hv else
      if h:y∈S.search.geo.frontier ∧ (S.search.available y).Nonempty then S.enter y h.1 h.2
      else S
    else S

theorem tryStep_position (y : Address) :
    (S.tryStep y).position=if S.feasible y then y else S.position := by
  classical
  unfold tryStep feasible
  split_ifs <;> simp_all [revisit,enter]

theorem tryStep_static (hb : 0<b) (y : Address) :
    (S.tryStep y).position=if treeAdjacent b S.position y ∧ y∈actualWalkable hb r.toPolicy ω
      then y else S.position := by
  classical
  rw [S.tryStep_position]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 ((S.feasible_iff_static hb y).mp h1))
  · exact False.elim (h1 ((S.feasible_iff_static hb y).mpr h2))
  · rfl

def attemptRun (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (propose : ℕ→Address→Address) : ℕ→ActualWalkerState r ω
  | 0 => initial r ω
  | n+1 => let S:=attemptRun r ω propose n; S.tryStep (propose n S.position)

def staticRun (b : ℕ) (W : Set Address) (propose : ℕ→Address→Address) : ℕ→Address
  | 0 => []
  | n+1 => let x:=staticRun b W propose n
    if treeAdjacent b x (propose n x) ∧ propose n x∈W then propose n x else x

theorem physical_attempt_static_path (hb : 0<b) (r : LocalRoute b k) (ω : Address ⊕ ℕ→Bool)
    (propose : ℕ→Address→Address) (n : ℕ) :
    (attemptRun r ω propose n).position=staticRun b (actualWalkable hb r.toPolicy ω) propose n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [attemptRun,tryStep_static _ hb,staticRun,ih]

#print axioms feasible_iff_static
#print axioms tryStep_static
#print axioms physical_attempt_static_path
end ActualWalkerState
end PushyBethe
