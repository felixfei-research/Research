import BoseChargedDyson
import BoseWindingGap

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

def siteBoundaryShift (Q : ℕ) (r : ℤ) : Mat (SiteConfig Q) :=
  fun i j => if (i.val : ℤ) = j.val + r then 1 else 0

def chargeAtSites {L : ℕ} (x y : Fin L) (w : ℕ) (z : Fin L) : ℤ :=
  (if z=x then (w:ℤ) else 0) - (if z=y then (w:ℤ) else 0)

theorem boundary_tensor_exact {L Q : ℕ} (x y : Fin L) (hxy : x ≠ y) (w : ℕ) :
    (BoseWinding.boundary (Q:=Q) x y w) =
      manySiteTensor (fun z => siteBoundaryShift Q (chargeAtSites x y w z)) := by
  ext a b
  simp only [BoseWinding.boundary,WindingTilt.hop,WindingTilt.Valid,
    manySiteTensor,siteBoundaryShift,chargeAtSites,sub_eq_add_neg]
  by_cases h : ∀ z : Fin L, ((a z).val : ℤ) = (b z).val +
      (if z=x then (w:ℤ) else 0) + -(if z=y then (w:ℤ) else 0)
  · rw [if_pos ⟨hxy,h⟩]
    have hz (z : Fin L) : ((a z).val : ℤ) = (b z).val +
        ((if z=x then (w:ℤ) else 0) + -(if z=y then (w:ℤ) else 0)) := by
      rw [←add_assoc]; exact h z
    simp [hz]
  · rw [if_neg (fun hz => h hz.2)]
    push_neg at h
    obtain ⟨z,hz⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    simp [←add_assoc,hz]

def boundaryReadout {L Q : ℕ} (x y : Fin L) (w : ℕ) : LatticeMatrix L Q →L[ℝ] ℝ :=
  traceCLM.comp ((LinearMap.mulLeft ℝ (BoseWinding.boundary (Q:=Q) x y w)).toContinuousLinearMap)

theorem boundaryReadout_positive {L Q : ℕ} (x y : Fin L) (w : ℕ) (X : LatticeMatrix L Q)
    (hX : EntryNonneg X) : 0 ≤ boundaryReadout x y w X := by
  change 0 ≤ (BoseWinding.boundary x y w * X).trace
  apply Finset.sum_nonneg
  intro i _
  exact mul_entry_nonneg (fun a b => by simp [BoseWinding.boundary,WindingTilt.hop]; split <;> norm_num) hX i i

theorem globalLatticeWord_boundary_pathKernels {E : Type*} {L Q : ℕ}
    (σ : PhysicalEndpoints E L) (β U μ J : ℝ)
    (hβJ : 0 ≤ β*J) (es : List (LatticeEvent E)) (x y : Fin L) (hxy : x ≠ y) (w : ℕ) :
    boundaryReadout (Q:=Q) x y w (globalLatticeWord σ β U μ J 1 0 es) =
      ∏ z, (siteBoundaryShift Q (chargeAtSites x y w z) *
        word Q β U μ J 0 (es.filterMap (latticeEventAt σ z))).trace := by
  change (BoseWinding.boundary x y w * globalLatticeWord σ β U μ J 1 0 es).trace = _
  rw [boundary_tensor_exact x y hxy,globalLatticeWord_tensor σ β U μ J hβJ,
    manySiteTensor_mul,manySiteTensor_trace]
  simp_rw [localExtendedWord_eq_original_word]

#print axioms boundary_tensor_exact
#print axioms globalLatticeWord_boundary_pathKernels
end BoseTransfer

namespace BoseTransfer

def shiftedPathKernel (Q : ℕ) (β U μ J : ℝ) (w : ℤ) (es : List Event) : ℝ :=
  (siteBoundaryShift Q w * word Q β U μ J 0 es).trace

theorem shiftedPathKernel_zero_of_imbalance (Q : ℕ) (β U μ J : ℝ) (w : ℤ) (es : List Event)
    (hw : w + wordDisplacement es ≠ 0) : shiftedPathKernel Q β U μ J w es = 0 := by
  unfold shiftedPathKernel Matrix.trace
  apply Finset.sum_eq_zero
  intro j _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  unfold siteBoundaryShift
  split
  · rename_i h
    rw [one_mul]
    by_contra hn
    have hp := word_nonzero_displacement β U μ J 0 es i j hn
    exact hw (by omega)
  · rw [zero_mul]

theorem shiftedPathKernel_nonnegative (Q : ℕ) (β U μ J : ℝ) (w : ℤ) (es : List Event) :
    0 ≤ shiftedPathKernel Q β U μ J w es := by
  unfold shiftedPathKernel Matrix.trace
  apply Finset.sum_nonneg
  intro j _
  apply mul_entry_nonneg _ (word_nonneg Q β U μ J 0 es)
  intro a b
  unfold siteBoundaryShift
  split <;> norm_num

theorem wordDisplacement_abs_bound (es : List Event) :
    -(es.length : ℤ) ≤ wordDisplacement es ∧ wordDisplacement es ≤ (es.length : ℤ) := by
  induction es with
  | nil => simp [wordDisplacement]
  | cons e es ih =>
    simp only [wordDisplacement,List.length_cons,Nat.cast_add,Nat.cast_one]
    unfold Event.chargeStep
    split <;> omega

theorem shiftedPathKernel_positive_at_budget (β U μ J : ℝ) (hβJ : 0 < β*J)
    (r : ℤ) (es : List Event) (h : r + wordDisplacement es = 0) :
    0 < shiftedPathKernel (2*es.length) β U μ J r es := by
  let j : SiteConfig (2*es.length) := ⟨es.length,by omega⟩
  let v : ℤ := es.length + wordDisplacement es
  have hb := wordDisplacement_abs_bound es
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hvr : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv
  let i : SiteConfig (2*es.length) := ⟨v.toNat,by dsimp [v] at hvr; omega⟩
  have hi : (i.val : ℤ) = j.val + wordDisplacement es := hvr
  have hj : (j.val : ℤ) = i.val + r := by omega
  have hp := word_positive_from_budget β U μ J hβJ 0 es i j (by rfl) (by dsimp [j]; omega) hi
  unfold shiftedPathKernel Matrix.trace
  apply Finset.sum_pos'
  · intro a _
    exact mul_entry_nonneg (fun x y => by unfold siteBoundaryShift; split <;> norm_num)
      (word_nonneg (2*es.length) β U μ J 0 es) a a
  · refine ⟨j,Finset.mem_univ _,?_⟩
    rw [Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.sum_pos'
    · intro k _
      exact mul_nonneg (by unfold siteBoundaryShift; split <;> norm_num)
        (word_nonneg (2*es.length) β U μ J 0 es k j)
    · exact ⟨i,Finset.mem_univ _,by simpa [siteBoundaryShift,hj] using hp⟩

def shiftedBondKernel (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (a b : BondHistory) : ℝ :=
  if Function.Injective (joinTimes a b) then
    shiftedPathKernel Q β U μ J r (joinEventsOn a b (Tuple.sort (joinTimes a b))) else 0

def infiniteShiftedKernel (β U μ J : ℝ) (r : ℤ) (a b : BondHistory) : ℝ≥0∞ :=
  ⨆ Q : ℕ, ENNReal.ofReal (shiftedBondKernel Q β U μ J r a b)

theorem actual_shifted_kernel_support (β U μ J : ℝ) (hβJ : 0 < β*J)
    (r : ℤ) (a b : BondHistory) (ht : Function.Injective (joinTimes a b)) :
    0 < infiniteShiftedKernel β U μ J r a b ↔ r + (historyCharge a - historyCharge b) = 0 := by
  let es := joinEventsOn a b (Tuple.sort (joinTimes a b))
  have hd : wordDisplacement es = historyCharge a - historyCharge b := joined_displacement .. 
  simp only [infiniteShiftedKernel,shiftedBondKernel,if_pos ht]
  constructor
  · intro h
    by_contra hc
    have hr : r + wordDisplacement es ≠ 0 := by simpa [hd] using hc
    simp_rw [show joinEventsOn a b (Tuple.sort (joinTimes a b)) = es from rfl,
      shiftedPathKernel_zero_of_imbalance _ β U μ J r es hr,ENNReal.ofReal_zero] at h
    simpa using h
  · intro h
    have hp := shiftedPathKernel_positive_at_budget β U μ J hβJ r es (by rw [hd]; exact h)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) (le_iSup_of_le (2*es.length) (by rfl))

#print axioms actual_shifted_kernel_support
end BoseTransfer
