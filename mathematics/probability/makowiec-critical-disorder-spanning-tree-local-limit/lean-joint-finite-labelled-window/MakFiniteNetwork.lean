import MakGibbsTree
import MakEmbedding
import MakLiteralCost

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer (Network)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Original complete-graph exposures, represented with arbitrary signs.
Diagonal pairs have zero incidence, and never appear as tree edges. -/
noncomputable def completeConductanceNetwork (x : Sym2 V→ℝ) (b : ℝ) : Network V (Sym2 V) :=
  { head := fun e => e.out.1
    tail := fun e => e.out.2
    conductance := fun e => Real.exp (-b*x e)
    positive := fun _ => Real.exp_pos _
    incidentSummable := fun _ => summable_of_finite_support (Set.toFinite _) }

noncomputable def completeCutGraph (x : Sym2 V→ℝ) (S : ℝ) : SimpleGraph V :=
  { Adj := fun u v => u≠v ∧ x s(u,v)≤S
    symm := fun u v h => ⟨Ne.symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩
    loopless := fun _ h => h.1 rfl }

theorem completeCutGraph_adj (x : Sym2 V→ℝ) (S : ℝ) (u v : V) :
    (completeCutGraph x S).Adj u v ↔ u≠v ∧ x s(u,v)≤S := Iff.rfl

/-- Literal Boltzmann factor is unchanged under the paper's scaled-cost
parametrization (x=nU), (b=β/n). -/
theorem complete_scaled_weight (U : Sym2 V→ℝ) (β n : ℝ) (hn : n≠0) (e : Sym2 V) :
    (completeConductanceNetwork (fun e => n*U e) (β/n)).conductance e =
      Real.exp (-β*U e) := by
  change Real.exp (-(β/n)*(n*U e)) = _
  congr 1
  field_simp

theorem cost_window_edges_mem (x : Sym2 V→ℝ) (S : ℝ) (u v : V)
    (huv : u≠v) : v∈(completeCutGraph x S).neighborSet u ↔ x s(u,v)≤S := by
  change (u≠v ∧ x s(u,v)≤S) ↔ _
  simp [huv]

end MakWindow
