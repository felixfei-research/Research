import BoseManyBondKernelMeasurable

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 1100000

theorem reindex_all_marked_shapes {E : Type*} [Fintype E]
    (F : (n : ℕ) → (Fin n → E × Bool) → ℝ≥0∞) :
    (∑' s : E → MarkShape, ∑' p : Equiv.Perm (Fin (totalShape s)),
      if manyBondValid (shapeLayout s) p then F _ (chronologicalLabels s (shapeLayout s) p) else 0) =
      ∑' n : ℕ, ∑ d : Fin n → E × Bool, F n d := by
  let e : ValidShapeShuffle E ≃ (Σ n, Fin n → E × Bool) :=
    shapeShuffleEquiv.trans (Equiv.sigmaCongrRight globalLabelLayout)
  have hsum (s : E → MarkShape) :
      (∑' p : {p : Equiv.Perm (Fin (totalShape s)) // manyBondValid (shapeLayout s) p},
        F _ (chronologicalLabels s (shapeLayout s) p.1)) =
      ∑' p : Equiv.Perm (Fin (totalShape s)), if manyBondValid (shapeLayout s) p then
        F _ (chronologicalLabels s (shapeLayout s) p) else 0 := by
    exact tsum_subtype {p | manyBondValid (shapeLayout s) p}
      (fun p => F _ (chronologicalLabels s (shapeLayout s) p))
  let J (s : E → MarkShape) (p : {p : Equiv.Perm (Fin (totalShape s)) // manyBondValid (shapeLayout s) p}) :=
    F _ (chronologicalLabels s (shapeLayout s) p.1)
  calc
    _ = ∑' s, ∑' p, J s p := tsum_congr fun s => (hsum s).symm
    _ = ∑' z : ValidShapeShuffle E, J z.1 z.2 := (ENNReal.tsum_sigma J).symm
    _ = ∑' z : Σ n, Fin n → E × Bool, F z.1 z.2 := e.tsum_eq (fun z => F z.1 z.2)
    _ = ∑' n, ∑' d, F n d := ENNReal.tsum_sigma F
    _ = _ := tsum_congr fun _ => tsum_fintype _

theorem actual_cycle_cutoff_history_partition {L Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, ENNReal.ofReal (∏ x, bondKernel Q β U μ J (H (C.symm x)) (H x))
        ∂(Measure.pi fun _ : Fin L => bondMeasure)) =
      ENNReal.ofReal (matExp ((-β) • (actualBoseCycleHamiltonian (by omega : 0 < L) U μ J :
        LatticeMatrix L Q)) 1).trace := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let M : (n : ℕ) → (Fin n → Fin L × Bool) → ℝ≥0∞ := fun n d =>
    ∫⁻ z in timeSimplex n 1, ENNReal.ofReal
      (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
        (actualLatticeCycleMark (Q:=Q) (by omega : 0 < L) β J) n 1 z d).trace
  let A := fun x (H : Fin L → BondHistory) => bondKernel Q β U μ J (H (C.symm x)) (H x)
  have ha (x : Fin L) : Measurable (A x) := by
    let f : (Fin L → BondHistory) → BondHistory × BondHistory := fun H => (H (C.symm x),H x)
    have hf : Measurable f := (measurable_pi_apply (C.symm x)).prodMk (measurable_pi_apply x)
    exact (actual_bond_kernel_measurable Q β U μ J).comp hf
  have hp : Measurable (fun H : Fin L → BondHistory => ∏ x : Fin L, A x H) :=
    Finset.measurable_prod (f := A) Finset.univ (fun x _ => ha x)
  have hm := hp.ennreal_ofReal
  let K := fun H : Fin L → BondHistory => ENNReal.ofReal (∏ x, bondKernel Q β U μ J (H (C.symm x)) (H x))
  change (∫⁻ H, K H ∂(Measure.pi fun _ : Fin L => bondMeasure)) = _
  apply (manyBond_measure_expansion K hm).trans
  calc
    _ = ∑' s : Fin L → MarkShape, ∑' p : Equiv.Perm (Fin (totalShape s)),
          if manyBondValid (shapeLayout s) p then M _ (chronologicalLabels s (shapeLayout s) p)
          else 0 := tsum_congr fun s => cycle_sector_trace_chronology hL β U μ J hβJ s (shapeLayout s)
    _ = ∑' n : ℕ, ∑ d : Fin n → Fin L × Bool, M n d := reindex_all_marked_shapes M
    _ = _ := actualCycleBose_cutoff_trace_marked (Q:=Q) hL β U μ J hβJ

#print axioms reindex_all_marked_shapes
#print axioms actual_cycle_cutoff_history_partition
end BoseTransfer
