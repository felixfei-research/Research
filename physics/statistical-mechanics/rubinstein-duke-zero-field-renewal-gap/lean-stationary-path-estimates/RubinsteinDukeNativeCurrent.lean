import RubinsteinDukeConditionalSpanCubic
open Finset
open scoped BigOperators
namespace RubinsteinDuke

/-- Actual signed current on every physical bond for one native clock.
The left bond is 0, interior bonds i+1, right bond n+1. -/
noncomputable def rdNativeBondCurrent {n:ℕ}(S:Finset (Fin (n+1))):
    RDAttempt n→ℕ→ℝ
 | Sum.inl i=>fun j=>if j=i.val+1 then indicatorAt S i.castSucc-indicatorAt S i.succ else 0
 | Sum.inr i=>fun j=>if i=0 then (if j=0 then 1-indicatorAt S 0 else 0)
   else if i=1 then (if j=0 then -indicatorAt S 0 else 0)
   else if i=2 then (if j=n+1 then -(1-indicatorAt S (Fin.last n)) else 0)
   else (if j=n+1 then indicatorAt S (Fin.last n) else 0)

noncomputable def rdNativeOccupancy {n:ℕ}(S:Finset (Fin (n+1)))(j:ℕ):ℝ:=
  if h:j<n+1 then indicatorAt S ⟨j,h⟩ else 0

theorem rd_native_bond_current_left {n:ℕ}(S:Finset (Fin (n+1)))(a:RDAttempt n):
    rdNativeBondCurrent S a 0=(rdAttemptLeftIncrement S a:ℝ):=by
  cases a with
  | inl i=>simp [rdNativeBondCurrent,rdAttemptLeftIncrement]
  | inr j=>
    fin_cases j <;> simp [rdNativeBondCurrent,rdAttemptLeftIncrement,indicatorAt]
    all_goals split_ifs <;> norm_num

/-- Sitewise conservation for the actual native occupation update on
every interior or endpoint site, including the inactive attempts. -/
theorem rd_native_attempt_conservation {n:ℕ}(S:Finset (Fin (n+1)))(a:RDAttempt n)(j:ℕ)(hj:j<n+1):
    rdNativeOccupancy (rdAttemptNext S a) j-rdNativeOccupancy S j=
      rdNativeBondCurrent S a j-rdNativeBondCurrent S a (j+1):=by
  let x:Fin (n+1):=⟨j,hj⟩
  simp only [rdNativeOccupancy,hj,dif_pos]
  change indicatorAt (rdAttemptNext S a) x-indicatorAt S x=_
  cases a with
  | inl i=>
    simp only [rdAttemptNext,rdNativeBondCurrent,indicatorAt,Finset.mem_map_equiv]
    by_cases h1:j=i.val
    · have hx:x=i.castSucc:=Fin.ext h1
      rw [hx]
      simp only [Equiv.symm_swap,Equiv.swap_apply_left]
      rw [if_neg (by omega: j≠i.val+1),if_pos (by omega:j+1=i.val+1)]
      ring
    · by_cases h2:j=i.val+1
      · have hx:x=i.succ:=Fin.ext h2
        rw [hx]
        simp only [Equiv.symm_swap,Equiv.swap_apply_right]
        rw [if_pos h2,if_neg (by omega:j+1≠i.val+1)]
        ring
      · have hx:x≠i.castSucc:=fun he=>h1 (congrArg Fin.val he)
        have hy:x≠i.succ:=fun he=>h2 (congrArg Fin.val he)
        rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hx hy]
        rw [if_neg h2,if_neg (by omega:j+1≠i.val+1)]
        ring
  | inr i=>
    fin_cases i <;> simp only [rdAttemptNext,rdNativeBondCurrent]
    · by_cases hj0:j=0
      · have hx:x=0:=Fin.ext hj0
        rw [hx]
        simp [hj0,indicatorAt]
      · have hx:x≠0:=fun h=>hj0 (congrArg Fin.val h)
        simp [hj0,indicatorAt,hx]
    · by_cases hj0:j=0
      · have hx:x=0:=Fin.ext hj0
        rw [hx]
        simp [hj0,indicatorAt]
      · have hx:x≠0:=fun h=>hj0 (congrArg Fin.val h)
        simp [hj0,indicatorAt,hx]
    · by_cases hjn:j=n
      · have hx:x=Fin.last n:=Fin.ext hjn
        rw [hx]
        simp [hjn,indicatorAt]
      · have hx:x≠Fin.last n:=fun h=>hjn (congrArg Fin.val h)
        simp [show j≠n+1 by omega,hjn,indicatorAt,hx]
    · by_cases hjn:j=n
      · have hx:x=Fin.last n:=Fin.ext hjn
        rw [hx]
        simp [hjn,indicatorAt]
      · have hx:x≠Fin.last n:=fun h=>hjn (congrArg Fin.val h)
        simp [show j≠n+1 by omega,hjn,indicatorAt,hx]

theorem rd_native_weighted_current_eq {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(a:RDAttempt n):
    rdWeightedCurrent (n+1) (2*d+1) (rdNativeBondCurrent S a)=rdAttemptCurrentIncrement d S a:=by
  unfold rdWeightedCurrent rdAttemptCurrentIncrement
  rw [rdTotalResistance_formula _ (by omega)]
  push_cast
  rw [show (n:ℝ)+1-1+2/(2*d+1)=(n:ℝ)+2/(2*d+1) by ring]
  congr 1
  cases a with
  | inl i=>
    rw [Finset.sum_eq_single (i.val+1)]
    · simp [rdNativeBondCurrent,rdAttemptRawIncrement,rdResistance,show i.val≠n by omega]
    · intro j hj hji
      simp [rdNativeBondCurrent,hji]
    · intro hj
      exact False.elim (hj (Finset.mem_range.mpr (by omega)))
  | inr i=>
    fin_cases i
    · rw [Finset.sum_eq_single 0]
      · simp [rdNativeBondCurrent,rdAttemptRawIncrement,rdResistance]; ring
      · intro j hj hji; simp [rdNativeBondCurrent,hji]
      · simp
    · rw [Finset.sum_eq_single 0]
      · simp [rdNativeBondCurrent,rdAttemptRawIncrement,rdResistance]; ring
      · intro j hj hji; simp [rdNativeBondCurrent,hji]
      · simp
    · rw [Finset.sum_eq_single (n+1)]
      · simp [rdNativeBondCurrent,rdAttemptRawIncrement,rdResistance]; ring
      · intro j hj hji; simp [rdNativeBondCurrent,hji]
      · simp
    · rw [Finset.sum_eq_single (n+1)]
      · simp [rdNativeBondCurrent,rdAttemptRawIncrement,rdResistance]; ring
      · intro j hj hji; simp [rdNativeBondCurrent,hji]
      · simp

theorem rd_native_left_weighted_height {n:ℕ}(d:ℝ)(hd:0≤d)(S:Finset (Fin (n+1)))(a:RDAttempt n):
    (rdAttemptLeftIncrement S a:ℝ)=rdAttemptCurrentIncrement d S a+
      rdActualHeight n d (rdAttemptNext S a)-rdActualHeight n d S:=by
  have h:=rd_actual_current_height_identity (n+1) (by omega) (2*d+1) (by positivity)
    (rdNativeOccupancy S) (rdNativeOccupancy (rdAttemptNext S a)) (rdNativeBondCurrent S a)
    (rd_native_attempt_conservation S a)
  rw [rd_native_bond_current_left,rd_native_weighted_current_eq] at h
  simpa only [rdActualHeight_matches_current_height,rdNativeOccupancy] using h


end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_bond_current_left
#print axioms RubinsteinDuke.rd_native_attempt_conservation

#print axioms RubinsteinDuke.rd_native_weighted_current_eq
#print axioms RubinsteinDuke.rd_native_left_weighted_height
