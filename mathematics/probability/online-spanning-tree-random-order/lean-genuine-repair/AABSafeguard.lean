import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace AABRepair

open SimpleGraph

variable {V : Type*}

def singletonEdge (x y : V) : SimpleGraph V := fromEdgeSet {s(x,y)}

theorem singletonEdge_adj {x y u v : V} (h : (singletonEdge x y).Adj u v) :
    (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by
  have hh := (fromEdgeSet_adj _).mp h
  simpa [Sym2.eq_iff] using hh.1

theorem absorb_single_reachable {G H : SimpleGraph V} (hle : G ≤ H) {x y : V}
    (hxy : H.Reachable x y) {u v : V} (h : (G ⊔ singletonEdge x y).Reachable u v) :
    H.Reachable u v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | tail _ he ih =>
    change G.Adj _ _ ∨ (singletonEdge x y).Adj _ _ at he
    rcases he with he | he
    · exact ih.trans ⟨Walk.cons (hle he) Walk.nil⟩
    · rcases singletonEdge_adj he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.trans hxy
      · exact ih.trans hxy.symm

structure Offer (V : Type*) where
  x : V
  y : V
  different : x ≠ y
  cheap : Bool

def Offer.graph (a : Offer V) : SimpleGraph V := singletonEdge a.x a.y

def OfferGraph : List (Offer V) → SimpleGraph V
  | [] => ⊥
  | a :: rest => OfferGraph rest ⊔ a.graph

noncomputable def step (A U : SimpleGraph V) (o : Offer V) : SimpleGraph V := by
  classical
  exact if ¬ A.Reachable o.x o.y ∧ (o.cheap = true ∨ ¬(A ⊔ U).Connected)
    then A ⊔ o.graph else A

theorem step_mono (A U : SimpleGraph V) (o : Offer V) : A ≤ step A U o := by
  classical
  unfold step
  split <;> first | exact le_sup_left | exact le_rfl

theorem step_protected (A U : SimpleGraph V) (o : Offer V)
    (h : ((A⊔U) ⊔ o.graph).Connected) : (step A U o ⊔ U).Connected := by
  classical
  unfold step
  split
  · simpa [sup_assoc,sup_comm,sup_left_comm] using h
  · rename_i hstop
    by_cases hab : (A⊔U).Connected
    · exact hab
    · have hh : A.Reachable o.x o.y := by
        by_contra hnr
        exact hstop ⟨hnr, Or.inr hab⟩
      letI := h.nonempty
      refine ⟨fun u v => ?_⟩
      exact absorb_single_reachable le_rfl (hh.mono le_sup_left) (h.preconnected u v)

noncomputable def run : SimpleGraph V → List (Offer V) → SimpleGraph V
  | A, [] => A
  | A, o :: rest => run (step A (OfferGraph rest) o) rest

theorem run_protected (A : SimpleGraph V) (l : List (Offer V))
    (h : (A ⊔ OfferGraph l).Connected) : (run A l).Connected := by
  induction l generalizing A with
  | nil => simpa [OfferGraph,run] using h
  | cons o rest ih =>
    apply ih
    apply step_protected
    simpa [OfferGraph,sup_assoc] using h

theorem run_mono (A : SimpleGraph V) (l : List (Offer V)) : A ≤ run A l := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons o rest ih => exact (step_mono A _ o).trans (ih _)

theorem step_cheap_connected (A U : SimpleGraph V) (o : Offer V) (hc : o.cheap = true) :
    (step A U o).Reachable o.x o.y := by
  classical
  unfold step
  split
  · exact ⟨Walk.cons (show A.Adj o.x o.y ∨ o.graph.Adj o.x o.y from Or.inr
      ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _,o.different⟩)) Walk.nil⟩
  · rename_i h
    by_contra hh
    exact h ⟨hh,Or.inl hc⟩

theorem run_contains_each_cheap (A : SimpleGraph V) (l : List (Offer V)) {o : Offer V}
    (ho : o∈l) (hc : o.cheap = true) : (run A l).Reachable o.x o.y := by
  induction l generalizing A with
  | nil => simp at ho
  | cons b rest ih =>
    rcases List.mem_cons.mp ho with h | h
    · subst b
      exact (step_cheap_connected A (OfferGraph rest) o hc).mono
        (run_mono (step A (OfferGraph rest) o) rest)
    · exact ih _ h

/-- Execute one price stage while retaining every edge offered after that
stage in the unseen graph used by the safeguard. -/
noncomputable def runStage (Later : SimpleGraph V) : SimpleGraph V → List (Offer V) → SimpleGraph V
  | A, [] => A
  | A, o :: rest => runStage Later (step A (Later ⊔ OfferGraph rest) o) rest

theorem stage_protected (Later A : SimpleGraph V) (l : List (Offer V))
    (h : (A ⊔ Later ⊔ OfferGraph l).Connected) :
    (runStage Later A l ⊔ Later).Connected := by
  induction l generalizing A with
  | nil => simpa [OfferGraph,runStage] using h
  | cons o rest ih =>
    apply ih
    suffices (step A (Later ⊔ OfferGraph rest) o ⊔ (Later ⊔ OfferGraph rest)).Connected by
      simpa [runStage,sup_assoc] using this
    apply step_protected
    simpa [OfferGraph,sup_assoc] using h

theorem stage_mono (Later A : SimpleGraph V) (l : List (Offer V)) : A ≤ runStage Later A l := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons o rest ih => exact (step_mono A _ o).trans (ih _)

theorem stage_contains_each_cheap (Later A : SimpleGraph V) (l : List (Offer V)) {o : Offer V}
    (ho : o∈l) (hc : o.cheap = true) : (runStage Later A l).Reachable o.x o.y := by
  induction l generalizing A with
  | nil => simp at ho
  | cons b rest ih =>
    rcases List.mem_cons.mp ho with h | h
    · subst b
      exact (step_cheap_connected A (Later ⊔ OfferGraph rest) o hc).mono
        (stage_mono Later (step A (Later ⊔ OfferGraph rest) o) rest)
    · exact ih _ h

end AABRepair
