import MakTrueFiniteTree
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp

open scoped ENNReal
open Finset
namespace MakWindow
variable (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]

def CompleteTree := { T : SimpleGraph V // T.IsTree }

noncomputable instance : Fintype (CompleteTree V) := by unfold CompleteTree; exact Fintype.ofFinite _
instance : Nonempty (CompleteTree V) := by
  obtain ⟨T,-,hT⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le
  exact ⟨⟨T,hT⟩⟩

noncomputable def treeCost (U : Sym2 V → ℝ) (T : CompleteTree V) : ℝ := by
  classical
  exact ∑ e∈T.val.edgeFinset, U e

noncomputable def treeWeight (U : Sym2 V → ℝ) (β : ℝ) (T : CompleteTree V) : ℝ :=
  Real.exp (-β * treeCost V U T)

noncomputable def treePartition (U : Sym2 V → ℝ) (β : ℝ) : ℝ :=
  ∑ T : CompleteTree V, treeWeight V U β T

theorem treePartition_pos (U : Sym2 V → ℝ) (β : ℝ) : 0 < treePartition V U β := by
  classical
  unfold treePartition
  exact sum_pos (fun T _ => Real.exp_pos _) univ_nonempty

/-- Literal finite Gibbs tree: normalized positive weight on the actual trees
of the complete graph, with the thermodynamic exponential of summed costs. -/
noncomputable def gibbsTree (U : Sym2 V → ℝ) (β : ℝ) : PMF (CompleteTree V) := by
  classical
  apply PMF.ofFintype (fun T => ENNReal.ofReal (treeWeight V U β T/treePartition V U β))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ =>
    div_nonneg (show 0 ≤ treeWeight V U β T from (Real.exp_pos _).le) (treePartition_pos V U β).le), ← sum_div]
  change ENNReal.ofReal (treePartition V U β / treePartition V U β) = 1
  rw [div_self (treePartition_pos V U β).ne', ENNReal.ofReal_one]

theorem gibbsTree_mass (U : Sym2 V → ℝ) (β : ℝ) (T : CompleteTree V) :
    gibbsTree V U β T =
      ENNReal.ofReal (Real.exp (-β * treeCost V U T)/treePartition V U β) := rfl

end MakWindow
