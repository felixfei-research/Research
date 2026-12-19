import BoseManyBondOpenTrace

open MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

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

theorem actual_cycle_history_partition_uncut {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, (∏ x, infiniteBondKernel β U μ J (H (C.symm x)) (H x))
        ∂(Measure.pi fun _ : Fin L => bondMeasure)) =
    ⨆ Q : ℕ, ENNReal.ofReal (matExp ((-β) • (actualBoseCycleHamiltonian (by omega : 0 < L) U μ J :
        LatticeMatrix L Q)) 1).trace := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let f := fun Q (H : Fin L → BondHistory) (x : Fin L) =>
    ENNReal.ofReal (bondKernel Q β U μ J (H (C.symm x)) (H x))
  have hmono H x : Monotone (fun Q => f Q H x) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (bondKernel_monotone β U μ J (a:=H (C.symm x)) (b:=H x) hij)
  have hmeas Q : Measurable (fun H : Fin L → BondHistory => ∏ x, f Q H x) := by
    apply Finset.measurable_prod
    intro x _
    let ev : (Fin L → BondHistory) → BondHistory × BondHistory := fun H => (H (C.symm x),H x)
    have hev : Measurable ev := (measurable_pi_apply (C.symm x)).prodMk (measurable_pi_apply x)
    exact ((actual_bond_kernel_measurable Q β U μ J).comp hev).ennreal_ofReal
  change (∫⁻ H, (∏ x, ⨆ Q, f Q H x) ∂_) = _
  simp_rw [monotone_prod_iSup _ (hmono _)]
  rw [lintegral_iSup (fun Q => hmeas Q) (fun i j hij H =>
    Finset.prod_le_prod' (fun x _ => hmono H x hij))]
  congr 1
  funext Q
  have hT := actual_cycle_cutoff_history_partition (Q:=Q) hL β U μ J hβJ
  rw [← hT]
  congr 1
  funext H
  exact (ENNReal.ofReal_prod_of_nonneg (fun x _ => bondKernel_nn Q β U μ J _ _)).symm

theorem actual_open_history_partition_uncut {L : ℕ} (hL : 3 ≤ L)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) :
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∫⁻ H, (∏ x, infiniteBondKernel β U μ J (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
        ∂(Measure.pi fun _ : Fin (L-1) => bondMeasure)) =
    ⨆ Q : ℕ, ENNReal.ofReal (matExp ((-β) • (BoseWinding.H U μ J :
        LatticeMatrix L Q)) 1).trace := by
  dsimp only
  let C := cycleNeighborEquiv (by omega : 0 < L)
  let f := fun Q (H : Fin (L-1) → BondHistory) (x : Fin L) =>
    ENNReal.ofReal (bondKernel Q β U μ J (closeOpenHistories H (C.symm x)) (closeOpenHistories H x))
  have hmono H x : Monotone (fun Q => f Q H x) := fun i j hij =>
    ENNReal.ofReal_le_ofReal (bondKernel_monotone β U μ J (a:=closeOpenHistories H (C.symm x)) (b:=closeOpenHistories H x) hij)
  have hmeas Q : Measurable (fun H : Fin (L-1) → BondHistory => ∏ x, f Q H x) := by
    apply Finset.measurable_prod
    intro x _
    let ev : (Fin (L-1) → BondHistory) → BondHistory × BondHistory := fun H => (closeOpenHistories H (C.symm x),closeOpenHistories H x)
    have hev : Measurable ev := (measurable_close_open_at (C.symm x)).prodMk (measurable_close_open_at x)
    exact ((actual_bond_kernel_measurable Q β U μ J).comp hev).ennreal_ofReal
  change (∫⁻ H, (∏ x, ⨆ Q, f Q H x) ∂_) = _
  simp_rw [monotone_prod_iSup _ (hmono _)]
  rw [lintegral_iSup (fun Q => hmeas Q) (fun i j hij H =>
    Finset.prod_le_prod' (fun x _ => hmono H x hij))]
  congr 1
  funext Q
  have hT := actual_open_cutoff_history_partition (Q:=Q) hL β U μ J hβJ
  rw [← hT]
  congr 1
  funext H
  exact (ENNReal.ofReal_prod_of_nonneg (fun x _ => bondKernel_nn Q β U μ J _ _)).symm

#print axioms actual_open_history_partition_uncut
#print axioms actual_cycle_history_partition_uncut
end BoseTransfer
