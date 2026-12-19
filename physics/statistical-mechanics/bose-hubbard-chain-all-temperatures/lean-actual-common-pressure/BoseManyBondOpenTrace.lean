import BoseManyBondCycleTrace
import BoseManyBondOpenSector

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 1100000

theorem measurable_close_open_at {L : ℕ} (x : Fin L) :
    Measurable fun H : Fin (L-1) → BondHistory => closeOpenHistories H x := by
  by_cases h : x.val < L-1
  · simpa only [closeOpenHistories,dif_pos h] using
      (measurable_pi_apply (⟨x.val,h⟩ : Fin (L-1)) :
        Measurable fun H : Fin (L-1) → BondHistory => H ⟨x.val,h⟩)
  · simp only [closeOpenHistories,dif_neg h,measurable_const]

theorem actual_open_cutoff_history_partition {L Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, ENNReal.ofReal (∏ x, bondKernel Q β U μ J (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
        ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) =
      ENNReal.ofReal (matExp ((-β) • (BoseWinding.H U μ J :
        LatticeMatrix L Q)) 1).trace := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let M : (n : ℕ) → (Fin n → Fin (L-1) × Bool) → ℝ≥0∞ := fun n d =>
    ∫⁻ z in timeSimplex n 1, ENNReal.ofReal
      (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
        (actualLatticeOpenMark (Q:=Q) β J) n 1 z d).trace
  let A := fun x (H : Fin (L-1) → BondHistory) => bondKernel Q β U μ J (closeOpenHistories H (C.symm x)) (closeOpenHistories H x)
  have ha (x : Fin L) : Measurable (A x) := by
    let f : (Fin (L-1) → BondHistory) → BondHistory × BondHistory := fun H => (closeOpenHistories H (C.symm x),closeOpenHistories H x)
    have hf : Measurable f := (measurable_close_open_at (C.symm x)).prodMk (measurable_close_open_at x)
    exact (actual_bond_kernel_measurable Q β U μ J).comp hf
  have hp : Measurable (fun H : Fin (L-1) → BondHistory => ∏ x : Fin L, A x H) :=
    Finset.measurable_prod (f := A) Finset.univ (fun x _ => ha x)
  have hm := hp.ennreal_ofReal
  let K := fun H : Fin (L-1) → BondHistory => ENNReal.ofReal (∏ x, bondKernel Q β U μ J (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
  change (∫⁻ H, K H ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) = _
  apply (manyBond_measure_expansion K hm).trans
  calc
    _ = ∑' s : Fin (L-1) → MarkShape, ∑' p : Equiv.Perm (Fin (totalShape s)),
          if manyBondValid (shapeLayout s) p then M _ (chronologicalLabels s (shapeLayout s) p)
          else 0 := tsum_congr fun s => open_sector_trace_chronology hL β U μ J hβJ s (shapeLayout s)
    _ = ∑' n : ℕ, ∑ d : Fin n → Fin (L-1) × Bool, M n d := reindex_all_marked_shapes M
    _ = _ := actualOpenBose_cutoff_trace_marked (Q:=Q) β U μ J hβJ

#print axioms actual_open_cutoff_history_partition
end BoseTransfer
