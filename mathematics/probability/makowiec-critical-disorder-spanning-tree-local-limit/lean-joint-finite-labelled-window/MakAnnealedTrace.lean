import MakActualFiniteLoss
import WiredVanishingVertex

open Matrix Finset MeasureTheory
open scoped InnerProductSpace ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [m : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem expected_finite_projection_loss (N : Ω → Network V (Sym2 V))
    (T : Ω → SimpleGraph V) (env : MeasurableSpace Ω)
    (hTree : ∀ᵐ ω ∂μ, (T ω).IsTree)
    (hMark : ∀ e, @Measurable Ω Bool m inferInstance (fun ω => treeMark T ω e))
    (hT : @HasConditionalTransfer (Sym2 V) _ Ω m μ (treeMark T)
      (fun ω => wiredKernel (N ω)) env)
    {ε : ℝ} (hε : 0<ε)
    (hK : ∀ e, Integrable (fun ω => wiredKernel (N ω) e e) μ)
    (hR : ∀ i, Integrable (fun ω => resolventMatrix (N ω) ε i i) μ) :
    ((∫ ω, ∑ e, (wiredKernel (N ω) e e - regularizedKernel (N ω) ε e e) ∂μ) /
      (Fintype.card V : ℝ)) =
      (∫ ω, (∑ i : V, rootMass (N ω) i ε) / (Fintype.card V : ℝ) ∂μ) -
        1/(Fintype.card V : ℝ) := by
  classical
  have hp := @expected_true_tree_trace Ω V _ _ m μ _ T hTree hMark (fun ω => wiredKernel (N ω)) env hT hK
  have hg : Integrable (fun ω => ε*trace (resolventMatrix (N ω) ε)) μ :=
    (integrable_finset_sum univ (fun i _ => hR i)).const_mul ε
  have hk : Integrable (fun ω => trace (fun e f => wiredKernel (N ω) e f : Matrix (Sym2 V) (Sym2 V) ℝ)) μ :=
    integrable_finset_sum univ (fun e _ => hK e)
  have hEq :
      (fun ω => ∑ e, (wiredKernel (N ω) e e - regularizedKernel (N ω) ε e e)) =
      (fun ω => ε*trace (resolventMatrix (N ω) ε) +
        trace (fun e f => wiredKernel (N ω) e f : Matrix (Sym2 V) (Sym2 V) ℝ) -
        (Fintype.card V : ℝ)) := by
    funext ω
    exact actual_finite_loss_trace (N ω) hε
  have hplus : Integrable (fun ω => ε*trace (resolventMatrix (N ω) ε) +
        trace (fun e f => wiredKernel (N ω) e f : Matrix (Sym2 V) (Sym2 V) ℝ)) μ := hg.add hk
  rw [hEq, integral_sub hplus (integrable_const _), integral_add hg hk]
  rw [show (∫ ω, trace (fun e f => wiredKernel (N ω) e f : Matrix (Sym2 V) (Sym2 V) ℝ) ∂μ) =
    (Fintype.card V : ℝ)-1 from hp]
  simp only [integral_const, measureReal_univ_eq_one, one_smul]
  have hsum (ω : Ω) : ε*trace (resolventMatrix (N ω) ε) = ∑ i : V, rootMass (N ω) i ε := by
    unfold trace rootMass
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_right, edge_basis_pairing]
    rfl
  simp_rw [hsum]
  rw [integral_div]
  ring

end MakWindow
