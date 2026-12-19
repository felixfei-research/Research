import BoseChargedOpenWord
import BoseManyBondCycleSector

open MeasureTheory Filter Set
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

theorem charged_open_sector_trace_chronology {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (s : Fin (L-1) → MarkShape)
    (idx : (Σ e, Fin (s e).1) ≃ Fin n) (a b : Fin L) (hab : a ≠ b) (w : ℕ) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ v, ENNReal.ofReal (∏ x, shiftedBondKernel Q β U μ J (chargeAtSites a b w x)
        (closeOpenHistories (manyBondHistory s v) (C.symm x))
        (closeOpenHistories (manyBondHistory s v) x))
        ∂(Measure.pi fun e => sectorMeasure (s e))) =
      ∑' p : Equiv.Perm (Fin n), if manyBondValid idx p then
        ∫⁻ z in timeSimplex n 1, ENNReal.ofReal
          (boundaryReadout (Q:=Q) a b w (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
            (actualLatticeOpenMark β J) n 1
            z (chronologicalLabels s idx p))) else 0 := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let F : Equiv.Perm (Fin n) → Times n → ℝ≥0∞ := fun p z => ENNReal.ofReal
    (boundaryReadout (Q:=Q) a b w (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (actualLatticeOpenMark β J) n 1 z (chronologicalLabels s idx p)))
  let G := fun v => ENNReal.ofReal (∏ x, shiftedBondKernel Q β U μ J (chargeAtSites a b w x)
      (closeOpenHistories (manyBondHistory s v) (C.symm x))
        (closeOpenHistories (manyBondHistory s v) x))
  change (∫⁻ v,G v ∂(Measure.pi fun e => sectorMeasure (s e))) = _
  refine Eq.trans ?_ (manyBond_product_exact_chronology idx F)
  have mp := manyBond_flatten_preserves_local_sectors idx
  change (∫⁻ v,G v ∂(Measure.pi fun e =>
      (volume : Measure (Times (s e).1)).restrict (timeSimplex (s e).1 1))) = _
  calc
    _ = ∫⁻ y, G ((manyBondFlatten idx).symm y)
          ∂((volume : Measure (Times n)).restrict (manyBondLocalSimplex idx)) := by
      symm
      simpa only [MeasurableEquiv.symm_apply_apply] using
        mp.lintegral_map_equiv (fun y => G ((manyBondFlatten idx).symm y))
          (manyBondFlatten idx)
    _ = ∫⁻ y, F (Tuple.sort y) (y ∘ Tuple.sort y)
          ∂((volume : Measure (Times n)).restrict (manyBondLocalSimplex idx)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_times_injective n)] with y hy
      let p := Tuple.sort y
      let H := manyBondHistory s ((manyBondFlatten idx).symm y)
      let g : (Σ e, Fin (H e).1.1) ≃ Fin n := idx.trans p.symm
      have hd (k : Fin n) : g.symm k = idx.symm (p k) := rfl
      have hv (k : Fin n) : (indexedPhysicalEvents H g k).time = y (p k) := by
        unfold indexedPhysicalEvents
        dsimp only
        rw [hd]
        change y (idx (idx.symm (p k))) = y (p k)
        rw [idx.apply_symm_apply]
      have hl (k : Fin n) :
          ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus) =
          chronologicalLabels s idx p k := by
        unfold indexedPhysicalEvents chronologicalLabels
        dsimp only
        rw [hd]
        rfl
      have hp : StrictMono fun k => (indexedPhysicalEvents H g k).time := by
        simp_rw [hv]
        exact (Tuple.monotone_sort y).strictMono_of_injective (hy.comp p.injective)
      have hw := open_marked_boundary_trace_bondKernels (Q:=Q) hL β U μ J hβJ H g hp a b hab w
      simp_rw [hv,hl] at hw
      exact congrArg ENNReal.ofReal hw.symm
    _ = _ := mp.lintegral_map_equiv (fun y => F (Tuple.sort y) (y ∘ Tuple.sort y))
        (manyBondFlatten idx)

#print axioms charged_open_sector_trace_chronology
end BoseTransfer
