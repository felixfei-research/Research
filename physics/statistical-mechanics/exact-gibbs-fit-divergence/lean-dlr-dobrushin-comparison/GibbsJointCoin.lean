import GibbsCoupling
open scoped BigOperators
open Set Function
namespace GibbsFit.Binary

noncomputable def jointCoin (p q : ℝ) : Bool → Bool → ℝ
  | true,true => min p q
  | false,false => 1-max p q
  | true,false => max (p-q) 0
  | false,true => max (q-p) 0

noncomputable def wordCoin (p : ℝ) : Bool → ℝ
  | false => 1-p
  | true => p

theorem jointCoin_nonneg {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (x y : Bool) : 0 ≤ jointCoin p q x y := by
  cases x <;> cases y <;> simp [jointCoin,hp.1,hp.2,hq.1,hq.2, sub_nonneg]
theorem jointCoin_row (p q : ℝ) (x : Bool) : (∑ y, jointCoin p q x y)=wordCoin p x := by
  rw [Fintype.sum_bool]
  rcases le_total p q with h | h <;> cases x <;>
    simp [jointCoin,wordCoin, min_eq_left, min_eq_right, max_eq_left,max_eq_right,
      sub_nonneg.mpr, sub_nonpos.mpr,h] <;> linarith
theorem jointCoin_symm (p q : ℝ) (x y : Bool) : jointCoin p q x y=jointCoin q p y x := by
  cases x <;> cases y <;> simp [jointCoin,min_comm,max_comm]
theorem jointCoin_column (p q : ℝ) (y : Bool) : (∑ x, jointCoin p q x y)=wordCoin q y := by
  calc
    _ = ∑ x, jointCoin q p y x := Finset.sum_congr rfl (fun x _=>jointCoin_symm _ _ _ _)
    _ = _ := jointCoin_row q p y
theorem jointCoin_discrepancy (p q : ℝ) :
    (∑ x : Bool, ∑ y : Bool, if x≠y then jointCoin p q x y else 0)=|p-q| := by
  simp only [Fintype.sum_bool]
  rcases le_total p q with h | h
  · simp [jointCoin,max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    <;> ring
  · simp [jointCoin,max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
end GibbsFit.Binary

