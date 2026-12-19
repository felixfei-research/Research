import BoseChargedMeasurable
import BoseChargedOpenSector

open MeasureTheory Set
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace BoseTransfer
open Classical
set_option maxHeartbeats 1100000

theorem physical_open_boundary_heat_marked {L Q : ℕ} (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (a b : Fin L) (w : ℕ) :
    (∑' n : ℕ, ∑ d : Fin n → (Fin (L-1) × Bool), ∫⁻ x in timeSimplex n 1,
      ENNReal.ofReal (boundaryReadout (Q:=Q) a b w (edgeMarkedTimeWord ((-β) •
        (BoseWinding.onsite U μ : LatticeMatrix L Q)) (actualLatticeOpenMark β J) n 1 x d))) =
    ENNReal.ofReal (boundaryReadout a b w (matExp ((-β) •
      (BoseWinding.H U μ J : LatticeMatrix L Q)) 1)) := by
  rw [weighted_edgeMarked_heat_exact _ _ _ (boundaryReadout_positive _ _ _),actualLatticeOpenGenerator]
  · intro i j hij
    simp [BoseWinding.onsite,Matrix.diagonal_apply_ne _ hij]
  · rintro ⟨e,c⟩ i j
    unfold actualLatticeOpenMark
    rw [Matrix.smul_apply,smul_eq_mul]
    apply mul_nonneg hβJ
    cases c <;> simp [BoseWinding.ordinaryHop,WindingTilt.hop] <;> split <;> positivity

theorem actual_charged_open_cutoff_history_partition {L Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (a b : Fin L) (hab : a ≠ b) (w : ℕ) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, ENNReal.ofReal (∏ x, shiftedBondKernel Q β U μ J (chargeAtSites a b w x) (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
        ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) =
      ENNReal.ofReal (boundaryReadout a b w (matExp ((-β) • (BoseWinding.H U μ J :
        LatticeMatrix L Q)) 1)) := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let M : (n : ℕ) → (Fin n → Fin (L-1) × Bool) → ℝ≥0∞ := fun n d =>
    ∫⁻ z in timeSimplex n 1, ENNReal.ofReal
      (boundaryReadout (Q:=Q) a b w (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
        (actualLatticeOpenMark (Q:=Q) β J) n 1 z d))
  let A := fun x (H : Fin (L-1) → BondHistory) => shiftedBondKernel Q β U μ J (chargeAtSites a b w x) (closeOpenHistories H (C.symm x)) (closeOpenHistories H x)
  have ha (x : Fin L) : Measurable (A x) := by
    let f : (Fin (L-1) → BondHistory) → BondHistory × BondHistory := fun H => (closeOpenHistories H (C.symm x),closeOpenHistories H x)
    have hf : Measurable f := (measurable_close_open_at (C.symm x)).prodMk (measurable_close_open_at x)
    exact (actual_shifted_bond_measurable Q β U μ J (chargeAtSites a b w x)).comp hf
  have hp : Measurable (fun H : Fin (L-1) → BondHistory => ∏ x : Fin L, A x H) :=
    Finset.measurable_prod (f := A) Finset.univ (fun x _ => ha x)
  have hm := hp.ennreal_ofReal
  let K := fun H : Fin (L-1) → BondHistory => ENNReal.ofReal (∏ x, shiftedBondKernel Q β U μ J (chargeAtSites a b w x) (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
  change (∫⁻ H, K H ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) = _
  apply (manyBond_measure_expansion K hm).trans
  calc
    _ = ∑' s : Fin (L-1) → MarkShape, ∑' p : Equiv.Perm (Fin (totalShape s)),
          if manyBondValid (shapeLayout s) p then M _ (chronologicalLabels s (shapeLayout s) p)
          else 0 := tsum_congr fun s => charged_open_sector_trace_chronology hL β U μ J hβJ s (shapeLayout s) a b hab w
    _ = ∑' n : ℕ, ∑ d : Fin n → Fin (L-1) × Bool, M n d := reindex_all_marked_shapes M
    _ = _ := physical_open_boundary_heat_marked (Q:=Q) β U μ J hβJ a b w

#print axioms actual_charged_open_cutoff_history_partition
end BoseTransfer
