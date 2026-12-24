import PushyBetheActualCurrentDivergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
open scoped BigOperators

namespace PushyBethe

variable {V : Type*} {b k : ℕ} (G : Geometry V b k)

/-- Connect the true physical root to a selected surviving token's
consumption vertex by the one actual finite ancestral path. -/
def Geometry.rootedCurrent (I : G.Edge → ℝ) (v : V) (x : List ℕ) : ℝ :=
  G.routedCurrent I x + traceCurrent [] (G.consumedAt v) 1 x

private theorem physicalDivergence_add (b : ℕ) (I J : List ℕ → ℝ) (a : List ℕ) :
    physicalDivergence b (fun x => I x+J x) a =
      physicalDivergence b I a+physicalDivergence b J a := by
  simp only [physicalDivergence,Finset.sum_add_distrib]
  ring

private theorem finite_stem_energy (t : List ℕ) :
    Summable (fun x : List ℕ => (traceCurrent [] t 1 x)^2) := by
  refine summable_of_sum_le (c := ((physicalTrace [] t).card : ℝ)) (fun _ => sq_nonneg _) ?_
  intro X
  calc
    _ = ∑ x ∈ X, if x ∈ physicalTrace [] t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold traceCurrent
      split_ifs <;> norm_num
    _ = ∑ _x ∈ X.filter (fun x => x ∈ physicalTrace [] t),(1 : ℝ) := by rw [Finset.sum_filter]
    _ = ((X.filter (fun x => x ∈ physicalTrace [] t)).card : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      exact_mod_cast (Finset.card_le_card
        (show X.filter (fun x => x ∈ physicalTrace [] t) ⊆ physicalTrace [] t from
          fun _ hx => (Finset.mem_filter.mp hx).2))

/-- Original Section 3 deterministic lift of a surviving token unit flow.
The input is a square-summable conserved **abstract** current; the output
lives on the true physical tree, has flux one at the walker root, and is
square summable. No probabilistic existence statement is a hypothesis hidden
inside the definition of the routed or rooted current. -/
theorem Geometry.actual_rooted_unit_flow (I : G.Edge → ℝ) (v : V)
    (hv : G.consumedAt v ≠ []) (hI : Summable (fun e => (I e)^2))
    (hdiv : ∀ a : List ℕ, G.abstractDivergence I a = if a = G.consumedAt v then 1 else 0) :
    (∀ a : List ℕ, physicalDivergence b (G.rootedCurrent I v) a =
      if a = [] then 1 else 0) ∧
    (∀ x : List ℕ, x ∉ G.walkable → G.rootedCurrent I v x = 0) ∧
    G.rootedCurrent I v [] = 0 ∧
    Summable (fun x => (G.rootedCurrent I v x)^2) := by
  let t := G.consumedAt v
  have ht : t ≠ [] := hv
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    have hlength : ([] : List ℕ).length < t.length := by
      simpa using Nat.pos_of_ne_zero (fun h => ht (List.length_eq_zero_iff.mp h))
    have hStem := single_trace_incidence (G.addressValid v) (s := ([] : List ℕ))
      (by simp) hlength a (1 : ℝ)
    have ha : G.abstractDivergence I a = if a = t then 1 else 0 := hdiv a
    change physicalDivergence b (fun x => G.routedCurrent I x+traceCurrent [] t 1 x) a = _
    rw [physicalDivergence_add,G.routed_preserves_divergence,ha,hStem]
    ring
  · intro x hx
    have hNot : x ∉ physicalTrace [] t := by
      intro hh
      have he := (physicalTrace_mem.mp hh).2.2
      have hMem : t.take x.length ∈ G.walkable := G.prefixClosed (G.consumedWalkable v) _
      exact hx (he ▸ hMem)
    change G.routedCurrent I x + traceCurrent [] t 1 x = 0
    rw [G.routed_zero_if_not_walkable I hx]
    simp [traceCurrent,hNot]
  · unfold Geometry.rootedCurrent
    rw [G.routed_zero_at_root I]
    simp [traceCurrent,physicalTrace_mem]
  · have hJ := (G.routed_infinite_energy I hI).1
    have hS := finite_stem_energy t
    have hB := (hJ.mul_left (2 : ℝ)).add (hS.mul_left (2 : ℝ))
    have hb : ∀ x : List ℕ, (G.rootedCurrent I v x)^2 ≤
        2*(G.routedCurrent I x)^2+2*(traceCurrent [] t 1 x)^2 := by
      intro x
      change (G.routedCurrent I x + traceCurrent [] t 1 x)^2 ≤ _
      nlinarith [sq_nonneg (G.routedCurrent I x-traceCurrent [] t 1 x)]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hb hB

end PushyBethe
