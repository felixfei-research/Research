import BoseChargedBoundary

open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

theorem cycle_word_boundary_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin L → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time)
    (x y : Fin L) (hxy : x ≠ y) (w : ℕ) :
    boundaryReadout (Q:=Q) x y w (globalLatticeWord (physicalCycleEndpoints hL) β U μ J 1 0
        (List.ofFn (indexedPhysicalEvents H g))) =
      ∏ z, shiftedBondKernel Q β U μ J (chargeAtSites x y w z)
        (H ((cycleNeighborEquiv (by omega : 0 < L)).symm z)) (H z) := by
  rw [globalLatticeWord_boundary_pathKernels _ _ _ _ _ hβJ _ _ _ hxy]
  apply Finset.prod_congr rfl
  intro z _
  let C := cycleNeighborEquiv (by omega : 0 < L)
  have hi (e : Fin L) : (physicalCycleEndpoints hL).right e = z ↔ e = C.symm z := by
    change C e = z ↔ e = C.symm z
    constructor
    · intro h
      rw [←h,C.symm_apply_apply]
    · intro h
      rw [h,C.apply_symm_apply]
  have ho (e : Fin L) : (physicalCycleEndpoints hL).left e = z ↔ e = z := Iff.rfl
  obtain ⟨hw,hj⟩ := indexed_physical_degree_two (physicalCycleEndpoints hL) H g z
    (C.symm z) z hi ho hs
  change (siteBoundaryShift Q (chargeAtSites x y w z) * word Q β U μ J 0
    ((List.ofFn (indexedPhysicalEvents H g)).filterMap (latticeEventAt (physicalCycleEndpoints hL) z))).trace =
    shiftedBondKernel Q β U μ J (chargeAtSites x y w z) (H (C.symm z)) (H z)
  rw [hw,shiftedBondKernel,if_pos hj,shiftedPathKernel]

theorem cycle_marked_boundary_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin L → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time)
    (x y : Fin L) (hxy : x ≠ y) (w : ℕ) :
    boundaryReadout (Q:=Q) x y w (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (actualLatticeCycleMark (by omega : 0 < L) β J) n 1
      (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus))) =
       ∏ z, shiftedBondKernel Q β U μ J (chargeAtSites x y w z)
          (H ((cycleNeighborEquiv (by omega : 0 < L)).symm z)) (H z) := by
  have hm : (actualLatticeCycleMark (Q:=Q) (by omega : 0 < L) β J) =
      fun d => physicalBondHop (physicalCycleEndpoints hL) β J d.1 d.2 := rfl
  rw [hm,edgeMarked_eq_globalLatticeWord]
  have he : latticeEventTuple n (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus)) =
      List.ofFn (indexedPhysicalEvents H g) := by
    unfold latticeEventTuple
    congr 1
  rw [he]
  exact cycle_word_boundary_trace_bondKernels hL β U μ J hβJ H g hs x y hxy w

theorem open_marked_boundary_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin (L-1) → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time)
    (x y : Fin L) (hxy : x ≠ y) (w : ℕ) :
    boundaryReadout (Q:=Q) x y w (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (actualLatticeOpenMark β J) n 1
      (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus))) =
       ∏ z, shiftedBondKernel Q β U μ J (chargeAtSites x y w z)
          (closeOpenHistories H ((cycleNeighborEquiv (by omega : 0 < L)).symm z))
          (closeOpenHistories H z) := by
  let c := fun d : Fin (L-1) × Bool => (BoseWinding.left d.1,d.2)
  have he : actualLatticeOpenMark (Q:=Q) (L:=L) β J =
      actualLatticeCycleMark (by omega : 0 < L) β J ∘ c := by
    funext d
    exact open_mark_is_cycle_nonwrap hL β J d.1 d.2
  rw [he,edgeMarkedTimeWord_map_labels]
  have hw := cycle_marked_boundary_trace_bondKernels (Q:=Q) hL β U μ J hβJ (closeOpenHistories H)
    ((openCycleEventEquiv H).symm.trans g)
    (by simpa only [open_extend_indexed_eq] using hs) x y hxy w
  simpa only [open_extend_indexed_eq, Function.comp_apply, c] using hw

#print axioms open_marked_boundary_trace_bondKernels
end BoseTransfer
