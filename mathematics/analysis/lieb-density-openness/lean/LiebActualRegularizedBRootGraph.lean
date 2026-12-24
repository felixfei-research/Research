import LiebActualGenericPairRootGraph

/-! Actual fixed-positive-ε residual b approximation in the physical
scalar Dirichlet root graph. Its literal compact-C1 approximants are
compositions of the input compact approximants; all value and jet
limits follow from the proved uniform scalar bounds. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

def actualRegularizedBGraphJet (δ ε : ℝ) (r s : ActualPhysicalRootApprox d) (j : J) (x : X) :=
  actualRegularizedBRJet δ ε (r.f x) (s.f x)*r.df j x+
    actualRegularizedBSJet δ ε (r.f x) (s.f x)*s.df j x

theorem actual_regularized_B_root_graph (Ω : Set X) (r s : ActualPhysicalRootApprox d)
    (hr : ActualRootDirichletSupported Ω r) (hs : ActualRootDirichletSupported Ω s)
    (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) :
    ∃ B : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω B ∧
      B.f=(fun x=>actualRegularizedB δ ε (r.f x) (s.f x)) ∧
      B.df=actualRegularizedBGraphJet δ ε r s := by
  obtain ⟨C,hC,hB⟩ := actual_regularized_B_coefficient_bound δ hδ hδ1
  obtain ⟨L,hL,hLip⟩ := actual_regularized_B_global_lipschitz δ hδ hδ1
  obtain ⟨hRC,hSC⟩ := actual_regularized_B_coefficients_continuous δ ε hδ hδ1 hε
  refine actual_generic_pair_root_graph Ω r s hr hs (actualRegularizedB δ ε)
    (actualRegularizedBRJet δ ε) (actualRegularizedBSJet δ ε) C L hC hL
    (actual_regularized_B_continuous δ ε) hRC hSC ?_ (actual_regularized_B_zero δ ε hε)
    (fun r s=>hB ε r s hε) (fun r s r' s'=>hLip ε r s r' s' hε) ?_
  · intro r s
    have h := actual_regularized_B_rad_bounds δ ε r s hδ hδ1 hε
    rw [abs_of_nonneg h.2.2.2.1]
    exact h.2.2.2.2
  · exact actual_regularized_B_derivative δ ε hδ hδ1 hε
#print axioms actual_regularized_B_root_graph
end LiebFiniteSpinSewing
