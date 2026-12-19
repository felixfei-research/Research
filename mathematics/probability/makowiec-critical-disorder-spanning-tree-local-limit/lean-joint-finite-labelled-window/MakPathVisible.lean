import MakPWITWindow
import MakWindowProbability

open Finset Set
namespace MakWindow

noncomputable def actualWindowBall (G : SimpleGraph PWVertex) (h : ∀ v, (G.neighborSet v).Finite)
    (r : ℕ) (v : PWVertex) : Finset PWVertex :=
  (finite_hopBall_of_neighbors G h r v).toFinset

theorem actual_windowBall_iff (G : SimpleGraph PWVertex)
    (h : ∀ v, (G.neighborSet v).Finite) (r : ℕ) (v w : PWVertex) :
    w ∈ actualWindowBall G h r v ↔ ∃ p : G.Walk v w, p.length≤r := by
  simp [actualWindowBall,inHopBall]

theorem actual_windowBall_symm (G : SimpleGraph PWVertex)
    (h : ∀ v, (G.neighborSet v).Finite) (r : ℕ) (v w : PWVertex)
    (hvw : w∈actualWindowBall G h r v) :
    v∈actualWindowBall G h r w := by
  obtain ⟨p,hp⟩ := (actual_windowBall_iff G h r v w).mp hvw
  exact (actual_windowBall_iff G h r w v).mpr ⟨p.reverse, by simpa using hp⟩

theorem actual_windowBall_via (G : SimpleGraph PWVertex)
    (h : ∀ v, (G.neighborSet v).Finite) (r : ℕ) (v w : PWVertex)
    (hvw : w∈actualWindowBall G h r v) :
    actualWindowBall G h r w ⊆ actualWindowBall G h (r+r) v := by
  intro y hy
  obtain ⟨p,hp⟩ := (actual_windowBall_iff G h r v w).mp hvw
  obtain ⟨q,hq⟩ := (actual_windowBall_iff G h r w y).mp hy
  exact (actual_windowBall_iff G h (r+r) v y).mpr ⟨p.append q, by
    simpa using Nat.add_le_add hp hq⟩

end MakWindow
