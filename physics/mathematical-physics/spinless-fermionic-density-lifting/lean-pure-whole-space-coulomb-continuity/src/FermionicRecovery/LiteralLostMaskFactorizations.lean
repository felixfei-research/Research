import FermionicRecovery.LiteralKeptLostPhysicalStates
import FermionicRecovery.ActualMinimumMaskQuotients

/-!
# The literal lost fibers are the actual minimum-ratio product masks

The zeroth lost branch uses the collision-lost state and only the first
particle keep factor. Every later branch uses the collision-kept state,
the earlier keep factors, and exactly one later lost factor. The common
factor √N is retained. This identifies the inputs of the actual strong
product theorem with the actual density deficit, not another mask family.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1000000

variable {d n : ℕ}

def actualLostBodyKind (j : Fin (n+1)) (i : Fin (n+1)) : MinimumMaskKind :=
  if j.val=0 then
    if i.val=0 then .keep else .one
  else if i.val<j.val then .keep
  else if i=j then .lost else .one

private noncomputable def keepNat (ε : ℝ) (a b : PhysicalPoint d → ℝ)
    (X : PhysicalConfig d n) (k : ℕ) :=
  if hk : k<n+1 then minimumKeep ε (a (X ⟨k,hk⟩)) (b (X ⟨k,hk⟩)) else 1

private theorem actual_keep_gate_positive {j : ℕ}
    (hj : 0 < j) (hJ : j<n+1) (δ ε : ℝ) (a b : PhysicalPoint d → ℝ)
    (X : PhysicalConfig d n) :
    literalKeepGateList δ ε a b j X = keepNat ε a b X j := by
  rw [literalKeepGateList,keepNat,dif_pos hJ,dif_pos hJ]
  generalize h : (⟨j,hJ⟩ : Fin (n+1)) = k
  cases k using Fin.cases with
  | zero =>
    have hVal := congrArg Fin.val h
    change j=0 at hVal
    omega
  | succ i => rfl

private theorem actual_lost_gate_positive {j : ℕ}
    (hj : 0 < j) (hJ : j<n+1) (δ ε : ℝ) (a b : PhysicalPoint d → ℝ)
    (X : PhysicalConfig d n) :
    literalLostGateList δ ε a b j X = minimumLost ε (a (X ⟨j,hJ⟩)) (b (X ⟨j,hJ⟩)) := by
  rw [literalLostGateList,dif_pos hJ]
  generalize h : (⟨j,hJ⟩ : Fin (n+1)) = k
  cases k using Fin.cases with
  | zero =>
    have hVal := congrArg Fin.val h
    change j=0 at hVal
    omega
  | succ i => rfl

private theorem actual_positive_prefix
    (j : Fin (n+1)) (hj : 0<j.val) (δ ε : ℝ) (a b : PhysicalPoint d → ℝ)
    (X : PhysicalConfig d n) :
    (minimumKeep ε (a (X 0)) (b (X 0)))*
      (∏ k ∈ Finset.range j.val, literalKeepGateList δ ε a b k X) =
      rationalCollisionKeep δ X*(∏ k ∈ Finset.range j.val, keepNat ε a b X k) := by
  have hMem : 0∈Finset.range j.val := Finset.mem_range.mpr hj
  have hG : literalKeepGateList δ ε a b 0 X = rationalCollisionKeep δ X := by
    simp only [literalKeepGateList,Nat.zero_lt_succ,dif_pos] <;> rfl
  have hM : keepNat ε a b X 0 = minimumKeep ε (a (X 0)) (b (X 0)) := by
    simp only [keepNat,Nat.zero_lt_succ,dif_pos] <;> rfl
  have hB : (∏ k ∈ (Finset.range j.val).erase 0, literalKeepGateList δ ε a b k X) =
      ∏ k ∈ (Finset.range j.val).erase 0, keepNat ε a b X k := by
    apply Finset.prod_congr rfl
    intro k hk
    have h0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hJ := Finset.mem_range.mp (Finset.mem_of_mem_erase hk)
    exact actual_keep_gate_positive (Nat.pos_of_ne_zero h0) (hJ.trans j.isLt) δ ε a b X
  rw [← Finset.mul_prod_erase _ (fun k => literalKeepGateList δ ε a b k X) hMem,
    ← Finset.mul_prod_erase _ (keepNat ε a b X) hMem,hG,hM,hB]
  ring

theorem literal_actual_lost_factorization
    (j : Fin (n+1)) (δ ε : ℝ) (a b : PhysicalPoint d → ℝ) (ψ : PhysicalConfig d n → ℂ)
    (X : PhysicalConfig d n) :
    literalPhysicalLost δ ε a b ψ j.val X =
      (√((n+1:ℕ):ℝ):ℂ)*
        (((∏ l, minimumMask (actualLostBodyKind j l) ε (a (X l)) (b (X l))) : ℝ):ℂ)*
        (if j.val=0 then (rationalCollisionLost δ X:ℂ)*ψ X else (rationalCollisionKeep δ X:ℂ)*ψ X) := by
  by_cases hj : j.val=0
  · have hG : literalLostGateList δ ε a b 0 X = rationalCollisionLost δ X := by
      simp only [literalLostGateList,Nat.zero_lt_succ,dif_pos] <;> rfl
    have hProd : (∏ l, minimumMask (actualLostBodyKind j l) ε (a (X l)) (b (X l))) =
        minimumKeep ε (a (X 0)) (b (X 0)) := by
      rw [Fin.prod_univ_succ]
      simp only [actualLostBodyKind,hj,if_pos,Fin.val_zero,
        Fin.val_succ,Nat.succ_ne_zero,if_false,minimumMask,Finset.prod_const_one,mul_one]
    simp only [literalPhysicalLost,hj,hG,Finset.range_zero,Finset.prod_empty,mul_one,if_pos,hProd,Complex.ofReal_mul]
    ring
  · have hPos := Nat.pos_of_ne_zero hj
    let F (k : ℕ) :=
      if k<j.val then keepNat ε a b X k
      else if k=j.val then minimumLost ε (a (X j)) (b (X j)) else 1
    have hFn (l : Fin (n+1)) :
        minimumMask (actualLostBodyKind j l) ε (a (X l)) (b (X l)) = F l.val := by
      by_cases hL : l.val<j.val
      · simp only [actualLostBodyKind,hj,if_false,if_pos hL,minimumMask,F,keepNat,dif_pos l.isLt,Fin.mk_val]
      · by_cases hJ : l=j
        · subst l
          simp [actualLostBodyKind,hj,minimumMask,F]
        · have hV : l.val≠j.val := fun hh => hJ (Fin.ext hh)
          simp only [actualLostBodyKind,hj,if_false,minimumMask,F,if_neg hL,if_neg hJ,if_neg hV]
    have hG0 : (∏ l, minimumMask (actualLostBodyKind j l) ε (a (X l)) (b (X l))) =
        (∏ k ∈ Finset.range (n+1), F k) := by
      calc
        _ = ∏ l : Fin (n+1), F l.val := Finset.prod_congr rfl fun l _ => hFn l
        _ = _ := Fin.prod_univ_eq_prod_range F (n+1)
    have hSub : Finset.range (j.val+1) ⊆ Finset.range (n+1) := by
      intro k hk
      exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le j.isLt)
    have hRange : (∏ k ∈ Finset.range (n+1), F k) = ∏ k ∈ Finset.range (j.val+1), F k := by
      symm
      apply Finset.prod_subset hSub
      intro k hk hNot
      have hGt : j.val<k := by
        have hn : ¬ k<j.val+1 := fun h => hNot (Finset.mem_range.mpr h)
        omega
      simp only [F,if_neg (not_lt_of_ge hGt.le),if_neg (ne_of_gt hGt)]
    have hProd : (∏ l, minimumMask (actualLostBodyKind j l) ε (a (X l)) (b (X l))) =
        (∏ k ∈ Finset.range j.val, keepNat ε a b X k)*minimumLost ε (a (X j)) (b (X j)) := by
      rw [hG0,hRange,Finset.prod_range_succ]
      have hFj : F j.val = minimumLost ε (a (X j)) (b (X j)) := by simp [F]
      rw [hFj]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      simp only [F,if_pos (Finset.mem_range.mp hk)]
    unfold literalPhysicalLost
    rw [if_neg hj,hProd,actual_lost_gate_positive hPos j.isLt]
    rw [mul_assoc (√((n+1:ℕ):ℝ)),actual_positive_prefix j hPos δ ε a b X]
    simp only [Complex.ofReal_mul]
    ring

end FermionicRecovery
