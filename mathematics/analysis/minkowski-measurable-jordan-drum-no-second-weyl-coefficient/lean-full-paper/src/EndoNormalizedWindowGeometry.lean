import EndoNormalizedWindows
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open EndoJordan

def endoRoomType (A : Bool) (j : ℕ) : Fin 3 :=
  if A then if Even j then 0 else 1 else 2

theorem endo_roomType_width (A : Bool) (j : ℕ) :
    EndoConnected.roomWidth (endoRoomType A j)=generatorWidth A j := by
  unfold endoRoomType generatorWidth
  split_ifs <;> norm_num [EndoConnected.roomWidth] <;> rfl

theorem endo_gap_normalized_bound (D : ℝ) (q n : ℕ) :
    gap D q n≤radius D q n*endoWindowRadius n := by
  unfold gap endoWindowRadius
  apply mul_le_mul_of_nonneg_left _ (radius_pos _ _ _).le
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg (n:ℝ)]

theorem endo_inter_normalized_bound {D : ℝ} (hD : 0<D) (q n : ℕ) :
    interGap D q n≤radius D q n*endoWindowRadius n := by
  unfold interGap endoWindowRadius
  apply mul_le_mul ((radius_antitone hD q) (Nat.le_succ n)) _ (Real.exp_pos _).le (radius_pos _ _ _).le
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg (n:ℝ)]

theorem endo_incoming_normalized_bound (D : ℝ) (q n : ℕ) :
    interGap D q n≤radius D q (n+1)*endoWindowRadius (n+1) := by
  unfold interGap endoWindowRadius
  apply mul_le_mul_of_nonneg_left _ (radius_pos _ _ _).le
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg (n:ℝ)]

theorem endo_room_vertical_face {a b : ℝ} {z : ℝ×ℝ} (hz : z∈Icc 0 a ×ˢ Icc 0 b)
    (hi : z∉Ioo 0 a ×ˢ Ioo 0 b) (hy : z.2∈Ioo 0 b) : z.1=0 ∨ z.1=a := by
  by_contra! H
  exact hi ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm H.1),lt_of_le_of_ne hz.1.2 H.2⟩,hy⟩

theorem endo_room_horizontal_face {a b : ℝ} {z : ℝ×ℝ} (hz : z∈Icc 0 a ×ˢ Icc 0 b)
    (hi : z∉Ioo 0 a ×ˢ Ioo 0 b) (hx : z.1∈Ioo 0 a) : z.2=0 ∨ z.2=b := by
  by_contra! H
  exact hi ⟨hx,⟨lt_of_le_of_ne hz.2.1 (Ne.symm H.1),lt_of_le_of_ne hz.2.2 H.2⟩⟩

#print axioms endo_gap_normalized_bound
#print axioms endo_inter_normalized_bound
#print axioms endo_incoming_normalized_bound
end EndoConnected
