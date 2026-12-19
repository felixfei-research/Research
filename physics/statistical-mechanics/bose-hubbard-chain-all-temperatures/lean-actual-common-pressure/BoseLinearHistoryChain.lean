import BoseEndpointBound

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

lemma infiniteShiftedKernel_zero_shift (β U μ J : ℝ) (a b : BondHistory) :
    infiniteShiftedKernel β U μ J 0 a b = infiniteBondKernel β U μ J a b := by
  have h (Q : ℕ) : siteBoundaryShift Q 0 = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [siteBoundaryShift]
    · have hn : i.val ≠ j.val := fun hh => h (Fin.ext hh)
      simp [siteBoundaryShift,Matrix.one_apply,h,hn]
  unfold infiniteShiftedKernel infiniteBondKernel
  congr 1
  funext Q
  simp [shiftedBondKernel,bondKernel,shiftedPathKernel,h,pathKernel]

def signedEndpointCharge {L : ℕ} (hl : 2 ≤ L) (w : ℤ) (i : Fin L) : ℤ :=
  chargeAtSites (if w<0 then BoseWinding.endpointRight L hl else BoseWinding.endpointLeft L hl)
    (if w<0 then BoseWinding.endpointLeft L hl else BoseWinding.endpointRight L hl) w.natAbs i

lemma signedEndpointCharge_eq {L : ℕ} (hl : 2 ≤ L) (w : ℤ) (i : Fin L) :
    signedEndpointCharge hl w i =
      (if i.val = 0 then w else 0) - (if i.val = L-1 then w else 0) := by
  have hl0 : BoseWinding.endpointLeft L hl = (⟨0,by omega⟩ : Fin L) := rfl
  have hlr : BoseWinding.endpointRight L hl = (⟨L-1,by omega⟩ : Fin L) := rfl
  by_cases h : w < 0
  · have hw : (w.natAbs : ℤ) = -w := by omega
    simp only [signedEndpointCharge,h,if_true,chargeAtSites,hw,hl0,hlr]
    have hn : L-1 ≠ 0 := by omega
    by_cases ha : i.val = 0 <;> by_cases hb : i.val = L-1 <;>
      simp [Fin.ext_iff,ha,hb,hn,Ne.symm hn]
  · have hw : (w.natAbs : ℤ) = w := by omega
    simp [signedEndpointCharge,h,chargeAtSites,hw,hl0,hlr,Fin.ext_iff]

lemma cycle_predecessor_nonzero {L : ℕ} (h : 0 < L) (i : Fin L) (hi : 0 < i.val) :
    (cycleNeighborEquiv h).symm i = ⟨i.val-1,by omega⟩ := by
  apply (cycleNeighborEquiv h).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val = (i.val-1+1)%L
  rw [show i.val-1+1=i.val by omega,Nat.mod_eq_of_lt i.isLt]

lemma cycle_predecessor_zero {L : ℕ} (h : 0 < L) (i : Fin L) (hi : i.val = 0) :
    (cycleNeighborEquiv h).symm i = ⟨L-1,by omega⟩ := by
  apply (cycleNeighborEquiv h).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val = (L-1+1)%L
  rw [hi,show L-1+1=L by omega,Nat.mod_self]

lemma close_open_on_index {L : ℕ} (H : Fin (L-1) → BondHistory) (i : Fin L) (h : i.val < L-1) :
    closeOpenHistories H i = H ⟨i.val,h⟩ := by
  unfold closeOpenHistories
  exact dif_pos h

lemma close_open_on_terminal {L : ℕ} (H : Fin (L-1) → BondHistory) (i : Fin L) (h : i.val = L-1) :
    closeOpenHistories H i = emptyBoseBondHistory := by
  unfold closeOpenHistories
  exact dif_neg (by omega)

theorem actual_signed_history_integrand_chain {n : ℕ} (β U μ J : ℝ) (w : ℤ)
    (H : Fin (n+1) → BondHistory) :
    let L := n+2
    let C := cycleNeighborEquiv (by omega : 0 < L)
    (∏ i : Fin L, infiniteShiftedKernel β U μ J (signedEndpointCharge (by omega) w i)
      (closeOpenHistories H (C.symm i)) (closeOpenHistories H i)) =
     infiniteShiftedKernel β U μ J w emptyBoseBondHistory (H 0) *
       (∏ i : Fin n, infiniteBondKernel β U μ J (H i.castSucc) (H i.succ)) *
       infiniteShiftedKernel β U μ J (-w) (H (Fin.last n)) emptyBoseBondHistory := by
  dsimp only
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  rw [mul_assoc]
  congr 1
  · rw [signedEndpointCharge_eq,cycle_predecessor_zero _ _ rfl]
    rw [close_open_on_terminal H (⟨n+2-1,by omega⟩ : Fin (n+2)) rfl,close_open_on_index (L:=n+2) H 0 (by change 0 < n+2-1; omega)]
    simp
  · congr 1
    · apply Finset.prod_congr rfl
      intro i _
      rw [signedEndpointCharge_eq,
        cycle_predecessor_nonzero _ _ (by simp)]
      have hl : (i.castSucc.succ : Fin (n+2)).val < n+2-1 := by
        change i.val+1 < n+2-1
        omega
      rw [close_open_on_index H _ hl,close_open_on_index (L:=n+2) H
        ⟨i.castSucc.succ.val-1,by omega⟩ (by change i.val+1-1 < n+2-1; omega)]
      change infiniteShiftedKernel β U μ J ((if i.val+1 = 0 then w else 0) -
        (if i.val+1 = n+2-1 then w else 0)) (H ⟨i.val+1-1,_⟩) (H i.succ) = _
      simp only [Nat.add_sub_cancel]
      have hn : i.val+1 ≠ n+2-1 := by omega
      simp [ne_of_lt i.isLt,infiniteShiftedKernel_zero_shift]
      congr 1
    · rw [signedEndpointCharge_eq,cycle_predecessor_nonzero _ _ (by simp)]
      rw [close_open_on_terminal H (Fin.last n).succ (by simp),
        close_open_on_index (L:=n+2) H ⟨(Fin.last n).succ.val-1,by omega⟩ (by simp)]
      simp
      congr 1

theorem actual_charged_partition_as_linear_chain {n : ℕ} (hn : 1 ≤ n)
    (β U μ J : ℝ) (hβJ : 0 ≤ β*J) (w : ℤ) :
    (∫⁻ H : Fin (n+1) → BondHistory,
     infiniteShiftedKernel β U μ J w emptyBoseBondHistory (H 0) *
       (∏ i : Fin n, infiniteBondKernel β U μ J (H i.castSucc) (H i.succ)) *
       infiniteShiftedKernel β U μ J (-w) (H (Fin.last n)) emptyBoseBondHistory
       ∂(Measure.pi fun _ : Fin (n+1) => bondMeasure)) =
      ⨆ Q : ℕ, ENNReal.ofReal (BoseWinding.chargedZ (n+2) Q (by omega) β U μ J w) := by
  calc
    _ = ∫⁻ H : Fin (n+1) → BondHistory,
        (∏ i : Fin (n+2), infiniteShiftedKernel β U μ J (signedEndpointCharge (by omega) w i)
          (closeOpenHistories H ((cycleNeighborEquiv (by omega : 0 < n+2)).symm i))
          (closeOpenHistories H i)) ∂(Measure.pi fun _ : Fin (n+1) => bondMeasure) := by
        exact lintegral_congr (fun H => (actual_signed_history_integrand_chain β U μ J w H).symm)
    _ = _ := actual_signed_charged_history_partition (by omega : 3 ≤ n+2) β U μ J hβJ w

#print axioms actual_charged_partition_as_linear_chain
#print axioms actual_signed_history_integrand_chain
end BoseTransfer
