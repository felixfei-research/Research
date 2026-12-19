import BoseChargedOpenTrace

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace BoseTransfer
open Classical

lemma shifted_nn (Q : ℕ) (β U μ J : ℝ) (r : ℤ) (a b : BondHistory) :
    0 ≤ shiftedBondKernel Q β U μ J r a b := by
  unfold shiftedBondKernel
  split
  · exact shiftedPathKernel_nonnegative ..
  · rfl

theorem shiftedPathKernel_monotone (β U μ J : ℝ) (r : ℤ) (es : List Event) :
    Monotone fun Q => shiftedPathKernel Q β U μ J r es := by
  intro Q R h
  unfold shiftedPathKernel Matrix.trace
  let e : SiteConfig Q ↪ SiteConfig R := ⟨incl h,incl_inj h⟩
  have hn (P : ℕ) (i j : SiteConfig P) : 0 ≤ siteBoundaryShift P r i j := by
    unfold siteBoundaryShift
    split <;> norm_num
  have hb : BlockLE h (siteBoundaryShift Q r * word Q β U μ J 0 es)
      (siteBoundaryShift R r * word R β U μ J 0 es) := by
    apply mul_block_le h (word_nonneg Q β U μ J 0 es) (word_nonneg R β U μ J 0 es) (hn R) _
      (word_increasing h β U μ J 0 es)
    intro i j
    exact le_rfl
  refine (Finset.sum_le_sum (fun i _ => hb i i)).trans ?_
  let f (k : SiteConfig R) := (siteBoundaryShift R r * word R β U μ J 0 es) k k
  change (∑ i : SiteConfig Q, f (e i)) ≤ _
  exact ((Finset.sum_map Finset.univ e f).symm.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
      mul_entry_nonneg (hn R) (word_nonneg R β U μ J 0 es) i i))

theorem shiftedBondKernel_monotone (β U μ J : ℝ) (r : ℤ) {a b : BondHistory} :
    Monotone fun Q => shiftedBondKernel Q β U μ J r a b := by
  intro Q R h
  by_cases ht : Function.Injective (joinTimes a b)
  · simpa only [shiftedBondKernel,if_pos ht] using shiftedPathKernel_monotone β U μ J r
      (joinEventsOn a b (Tuple.sort (joinTimes a b))) h
  · simp only [shiftedBondKernel,if_neg ht,le_refl]

private theorem monotone_prod_iSup {E : Type*} (a : ℕ → E → ℝ≥0∞) (h : ∀ e, Monotone (a · e))
    (S : Finset E) :
    (∏ e ∈ S, ⨆ Q, a Q e) = ⨆ Q, ∏ e ∈ S, a Q e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    simp only [Finset.prod_insert he,ih]
    rw [ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun j => ?_
      refine (mul_le_mul' (h e (le_max_left i j)) ?_).trans (le_iSup (fun Q => a Q e * ∏ x ∈ S, a Q x) (max i j))
      exact Finset.prod_le_prod' fun x _ => h x (le_max_right i j)
    · exact iSup_le fun i => le_iSup_of_le i (le_iSup (fun j => a i e * ∏ x ∈ S, a j x) i)

theorem actual_boundary_history_partition_uncut {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (a b : Fin L) (hab : a ≠ b) (w : ℕ) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, (∏ x, infiniteShiftedKernel β U μ J (chargeAtSites a b w x) (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
        ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) =
    ⨆ Q : ℕ, ENNReal.ofReal (boundaryReadout a b w (matExp ((-β) • (BoseWinding.H U μ J :
        LatticeMatrix L Q)) 1)) := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let f := fun Q (H : Fin (L-1) → BondHistory) (x : Fin L) =>
    ENNReal.ofReal (shiftedBondKernel Q β U μ J (chargeAtSites a b w x) (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
  have hmono H x : Monotone (fun Q => f Q H x) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (shiftedBondKernel_monotone β U μ J (chargeAtSites a b w x) (a:=closeOpenHistories H (C.symm x)) (b:=closeOpenHistories H x) hij)
  have hmeas Q : Measurable (fun H : Fin (L-1) → BondHistory => ∏ x, f Q H x) := by
    apply Finset.measurable_prod
    intro x _
    let ev : (Fin (L-1) → BondHistory) → BondHistory × BondHistory := fun H => (closeOpenHistories H (C.symm x),closeOpenHistories H x)
    have hev : Measurable ev := (measurable_close_open_at (C.symm x)).prodMk (measurable_close_open_at x)
    exact ((actual_shifted_bond_measurable Q β U μ J (chargeAtSites a b w x)).comp hev).ennreal_ofReal
  change (∫⁻ H, (∏ x, ⨆ Q, f Q H x) ∂_) = _
  simp_rw [monotone_prod_iSup _ (hmono _)]
  rw [lintegral_iSup (fun Q => hmeas Q) (fun i j hij H =>
    Finset.prod_le_prod' (fun x _ => hmono H x hij))]
  congr 1
  funext Q
  have hT := actual_charged_open_cutoff_history_partition (Q:=Q) hL β U μ J hβJ a b hab w
  rw [← hT]
  congr 1
  funext H
  exact (ENNReal.ofReal_prod_of_nonneg (fun x _ => shifted_nn Q β U μ J (chargeAtSites a b w x) _ _)).symm


theorem actual_signed_charged_history_partition {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (w : ℤ) :
    let hl : 2 ≤ L := by omega
    let x := BoseWinding.endpointLeft L hl
    let y := BoseWinding.endpointRight L hl
    let a := if w < 0 then y else x
    let b := if w < 0 then x else y
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, (∏ i, infiniteShiftedKernel β U μ J (chargeAtSites a b w.natAbs i)
      (closeOpenHistories H (C.symm i)) (closeOpenHistories H i))
      ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) =
      ⨆ Q : ℕ, ENNReal.ofReal (BoseWinding.chargedZ L Q hl β U μ J w) := by
  dsimp only
  have hxy : BoseWinding.endpointLeft L (by omega) ≠ BoseWinding.endpointRight L (by omega) := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = L-1 at hh
    omega
  by_cases h : w < 0
  · simp only [if_pos h]
    rw [actual_boundary_history_partition_uncut hL β U μ J hβJ _ _ hxy.symm]
    congr 1
    funext Q
    unfold BoseWinding.chargedZ
    simp [h,BoseWinding.E,matExp,boundaryReadout,traceCLM]
  · simp only [if_neg h]
    rw [actual_boundary_history_partition_uncut hL β U μ J hβJ _ _ hxy]
    congr 1
    funext Q
    unfold BoseWinding.chargedZ
    simp [h,BoseWinding.E,matExp,boundaryReadout,traceCLM]

#print axioms actual_boundary_history_partition_uncut
#print axioms actual_signed_charged_history_partition
end BoseTransfer
