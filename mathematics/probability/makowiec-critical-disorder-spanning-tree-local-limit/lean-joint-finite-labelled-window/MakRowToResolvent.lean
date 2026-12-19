import MakPhysicalCutConvergence
import MakObservedPolynomials
open Filter Finset
open scoped Topology
namespace MakWindow
variable {V : Type*} [DecidableEq V]

theorem exact_row_to_all_local_powers
    (N : ℕ→BoundedConductances V) (N₀ : BoundedConductances V)
    (D : ℝ) (hD : ∀ n,(N n).D=D) (hD₀ : N₀.D=D)
    (G : SimpleGraph V) (hh : ∀ i j,j∈N₀.nbr i → i=j ∨ G.Adj i j)
    (hr : ∀ i, ∀ᶠ n in atTop,(N n).nbr i=N₀.nbr i)
    (hc : ∀ i j,Tendsto (fun n => (N n).c i j) atTop (𝓝 (N₀.c i j)))
    {ε : ℝ} (hε : 0<ε) (k : ℕ) (x : V) (f : ℕ→L2 V) (f₀ : L2 V)
    (hf : ∀ i,Tendsto (fun n => f n i) atTop (𝓝 (f₀ i))) :
    Tendsto (fun n => ((((N n).step hε).operator^k) (f n)) x)
      atTop (𝓝 ((((N₀.step hε).operator^k) f₀) x)) := by
  let C : V→Finset V := fun i => insert i (N₀.nbr i)
  have hSub (i : V) : N₀.nbr i ⊆ C i := subset_insert _ _
  have hE (i : V) : ∀ᶠ n in atTop,(N n).nbr i⊆C i := (hr i).mono fun n h => h ▸ hSub i
  refine local_sparse_power_tendsto G (fun n => (N n).step hε) (N₀.step hε) C f f₀ k x
    (fun i _ => ⟨?_,?_⟩) (fun i j hj => ?_) (fun i _ j _ => ?_) hf
  · rfl
  · exact (hr i).mono fun n h => by
      change insert i ((N n).nbr i) ⊆ insert i (N₀.nbr i)
      rw [h]
  · rcases mem_insert.mp hj with rfl|hj'
    · exact Or.inl rfl
    · exact hh i j hj'
  · exact physical_step_coeff_tendsto N N₀ D hD hD₀ hε i j (C i)
      (hSub i) (hE i) (hc i j) fun z _ => hc i z

end MakWindow
