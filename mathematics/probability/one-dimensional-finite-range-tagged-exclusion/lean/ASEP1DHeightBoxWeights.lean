import ASEP1DLabMovingFieldL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightClip (x : ℝ) : ℝ := min 1 (max 0 x)
def heightBoxWeight (N : ℕ) (y : ℝ) (k : ℤ) : ℝ :=
  (heightClip (y + N - k) - heightClip (y - k)) / N
theorem heightClip_nonneg (x : ℝ) : 0 ≤ heightClip x := by
  exact le_min (by norm_num) (le_max_left _ _)
theorem heightClip_le_one (x : ℝ) : heightClip x ≤ 1 := min_le_left _ _
theorem heightClip_of_nonpos (x : ℝ) (h : x ≤ 0) : heightClip x = 0 := by
  simp [heightClip, max_eq_left h]
theorem heightClip_of_one_le (x : ℝ) (h : 1 ≤ x) : heightClip x = 1 := by
  simp [heightClip, max_eq_right (show 0 ≤ x by linarith), min_eq_left h]
theorem heightClip_of_unit (x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) : heightClip x = x := by
  simp [heightClip,max_eq_right h,min_eq_right h']
theorem heightClip_mono : Monotone heightClip := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl h)
theorem heightBoxWeight_nonneg (N : ℕ) (y : ℝ) (k : ℤ) :
    0 ≤ heightBoxWeight N y k := by
  unfold heightBoxWeight
  exact div_nonneg (sub_nonneg.mpr (heightClip_mono (by linarith [Nat.cast_nonneg (α:=ℝ) N]))) (by positivity)
theorem heightBoxWeight_le (N : ℕ) (y : ℝ) (k : ℤ) :
    heightBoxWeight N y k ≤ 1 / (N:ℝ) := by
  unfold heightBoxWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [heightClip_nonneg (y-k),heightClip_le_one (y+N-k)]
theorem heightBoxWeight_below (N : ℕ) (y : ℝ) (k : ℤ) (h : (k:ℝ) ≤ y-1) :
    heightBoxWeight N y k = 0 := by
  unfold heightBoxWeight
  rw [heightClip_of_one_le _ (by linarith [Nat.cast_nonneg (α:=ℝ) N]),
      heightClip_of_one_le _ (by linarith)]
  simp
theorem heightBoxWeight_above (N : ℕ) (y : ℝ) (k : ℤ) (h : y+N ≤ (k:ℝ)) :
    heightBoxWeight N y k = 0 := by
  unfold heightBoxWeight
  rw [heightClip_of_nonpos _ (by linarith),heightClip_of_nonpos _ (by linarith [Nat.cast_nonneg (α:=ℝ) N])]
  simp
theorem heightBoxWeight_floor (N : ℕ) (hN : 0 < N) (y : ℝ) :
    heightBoxWeight N y ⌊y⌋ = (1-(y-⌊y⌋))/N := by
  unfold heightBoxWeight
  have h0:=Int.floor_le y
  have h1:=Int.lt_floor_add_one y
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [heightClip_of_one_le _ (by linarith),heightClip_of_unit _ (by linarith) (by linarith)]
theorem heightBoxWeight_right (N : ℕ) (hN : 0 < N) (y : ℝ) :
    heightBoxWeight N y (⌊y⌋ + (N:ℤ)) = (y-⌊y⌋)/N := by
  unfold heightBoxWeight
  push_cast
  have h0:=Int.floor_le y
  have h1:=Int.lt_floor_add_one y
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [heightClip_of_nonpos (y - (((⌊y⌋:ℤ):ℝ) + N)) (by linarith)]
  have he : y + (N:ℝ) - (((⌊y⌋:ℤ):ℝ) + N) = y-⌊y⌋ := by ring
  rw [he,heightClip_of_unit _ (by linarith) (by linarith)]
  simp
theorem heightBoxWeight_inside (N : ℕ) (y : ℝ) (k : ℤ)
    (h : ⌊y⌋ < k) (h' : k < ⌊y⌋+(N:ℤ)) :
    heightBoxWeight N y k = 1/N := by
  have h0:=Int.floor_le y
  have h1:=Int.lt_floor_add_one y
  have hk : ((⌊y⌋:ℤ):ℝ)+1 ≤ k := by exact_mod_cast (show ⌊y⌋+1≤k by omega)
  have hk' : (k:ℝ)+1 ≤ ((⌊y⌋:ℤ):ℝ)+N := by exact_mod_cast (show k+1≤⌊y⌋+(N:ℤ) by omega)
  unfold heightBoxWeight
  rw [heightClip_of_one_le _ (by linarith),heightClip_of_nonpos _ (by linarith)]
  simp
#print axioms heightBoxWeight_floor
#print axioms heightBoxWeight_right
#print axioms heightBoxWeight_inside
end
end ASEP1D
