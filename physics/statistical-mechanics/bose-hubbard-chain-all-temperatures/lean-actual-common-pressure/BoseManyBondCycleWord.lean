import BoseManyBondLocalOrder
import BoseExactDyson

noncomputable section
namespace BoseTransfer

private theorem cycle_neighbor_val {L : ℕ} (h : 0 < L) (i : Fin L) :
    (actualCyclicNeighbor L h i).val = if i.val+1 < L then i.val+1 else 0 := by
  unfold actualCyclicNeighbor
  dsimp
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have hh : i.val+1 = L := by omega
    rw [hh,Nat.mod_self]

theorem cycle_neighbor_injective {L : ℕ} (h : 0 < L) :
    Function.Injective (actualCyclicNeighbor L h) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  rw [cycle_neighbor_val,cycle_neighbor_val] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

def cycleNeighborEquiv {L : ℕ} (h : 0 < L) : Fin L ≃ Fin L :=
  Equiv.ofBijective _ ⟨cycle_neighbor_injective h,
    Finite.surjective_of_injective (cycle_neighbor_injective h)⟩

def physicalCycleEndpoints {L : ℕ} (h : 3 ≤ L) : PhysicalEndpoints (Fin L) L where
  left := id
  right := actualCyclicNeighbor L (by omega)
  distinct := by
    intro e he
    have hv := congrArg Fin.val he
    change e.val = (actualCyclicNeighbor L _ e).val at hv
    rw [cycle_neighbor_val] at hv
    split at hv <;> omega

theorem cycle_word_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin L → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time) :
    (globalLatticeWord (Q:=Q) (physicalCycleEndpoints hL) β U μ J 1 0
        (List.ofFn (indexedPhysicalEvents H g))).trace =
      ∏ x, bondKernel Q β U μ J (H ((cycleNeighborEquiv (by omega : 0 < L)).symm x)) (H x) := by
  rw [globalLatticeWord_trace_pathKernels _ _ _ _ _ hβJ]
  classical
  apply Finset.prod_congr rfl
  intro x _
  let C := cycleNeighborEquiv (by omega : 0 < L)
  have hi (e : Fin L) : (physicalCycleEndpoints hL).right e = x ↔ e = C.symm x := by
    change C e = x ↔ e = C.symm x
    constructor
    · intro h
      rw [←h,C.symm_apply_apply]
    · intro h
      rw [h,C.apply_symm_apply]
  have ho (e : Fin L) : (physicalCycleEndpoints hL).left e = x ↔ e = x := Iff.rfl
  obtain ⟨hw,hj⟩ := indexed_physical_degree_two (physicalCycleEndpoints hL) H g x
    (C.symm x) x hi ho hs
  change pathKernel Q β U μ J ((List.ofFn (indexedPhysicalEvents H g)).filterMap
    (latticeEventAt (physicalCycleEndpoints hL) x)) = bondKernel Q β U μ J (H (C.symm x)) (H x)
  rw [hw,bondKernel,if_pos hj]

theorem cycle_marked_trace_bondKernels {L n Q : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J)
    (H : Fin L → BondHistory) (g : (Σ e, Fin (H e).1.1) ≃ Fin n)
    (hs : StrictMono fun k => (indexedPhysicalEvents H g k).time) :
    (edgeMarkedTimeWord ((-β) • (BoseWinding.onsite U μ : LatticeMatrix L Q))
      (actualLatticeCycleMark (by omega : 0 < L) β J) n 1
      (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus))).trace =
       ∏ x, bondKernel Q β U μ J (H ((cycleNeighborEquiv (by omega : 0 < L)).symm x)) (H x) := by
  have hm : (actualLatticeCycleMark (Q:=Q) (by omega : 0 < L) β J) =
      fun d => physicalBondHop (physicalCycleEndpoints hL) β J d.1 d.2 := rfl
  rw [hm,edgeMarked_eq_globalLatticeWord]
  have he : latticeEventTuple n (fun k => (indexedPhysicalEvents H g k).time)
      (fun k => ((indexedPhysicalEvents H g k).edge,(indexedPhysicalEvents H g k).plus)) =
      List.ofFn (indexedPhysicalEvents H g) := by
    unfold latticeEventTuple
    congr 1
  rw [he]
  exact cycle_word_trace_bondKernels hL β U μ J hβJ H g hs

#print axioms cycle_marked_trace_bondKernels
end BoseTransfer
