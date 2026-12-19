import LondonCoulombKernel

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace LondonUniform
noncomputable section

def cutEvent (x y : ℝ) : Set ℝ := {t | t∈Ico 0 1 ∧ ⌊x+t⌋≠⌊y+t⌋}

theorem shifted_floor_cut_measure (x y : ℝ) :
    volume (cutEvent x y) ≤ ENNReal.ofReal |x-y| := by
  wlog hxy : x≤y generalizing x y
  · have he : cutEvent x y = cutEvent y x := by ext t; simp [cutEvent,ne_comm]
    rw [he,abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 hxy)]
  let u := Int.fract x
  let w := y-x
  have hu : 0≤u := Int.fract_nonneg x
  have hu' : u<1 := Int.fract_lt_one x
  have hw : 0≤w := sub_nonneg.2 hxy
  by_cases hw' : w≤1
  · let A : Set ℝ := Ico (max 0 (1-u-w)) (1-u)
    let B : Set ℝ := Ico (2-u-w) 1
    have hsub : cutEvent x y ⊆ A∪B := by
      intro t ht
      rcases ht with ⟨ht, hn⟩
      have h1 : x+t = (u+t)+(⌊x⌋:ℝ) := by unfold u Int.fract; ring
      have h2 : y+t = (u+t+w)+(⌊x⌋:ℝ) := by unfold u w Int.fract; ring
      rw [h1,h2,Int.floor_add_intCast,Int.floor_add_intCast,ne_eq,add_left_inj] at hn
      by_cases hsplit : u+t<1
      · left
        have hge : 1 ≤ u+t+w := by
          by_contra hh
          apply hn
          rw [Int.floor_eq_zero_iff.2 ⟨by linarith [ht.1],hsplit⟩,
            Int.floor_eq_zero_iff.2 ⟨by linarith [ht.1],lt_of_not_ge hh⟩]
        exact ⟨max_le ht.1 (by linarith),by linarith⟩
      · right
        have hl : 1≤u+t := le_of_not_gt hsplit
        have ht' := ht.2
        have hge : 2 ≤ u+t+w := by
          by_contra hh
          apply hn
          rw [show ⌊u+t⌋=1 from Int.floor_eq_iff.2 (by push_cast; exact ⟨hl,by linarith⟩),
            show ⌊u+t+w⌋=1 from Int.floor_eq_iff.2
              (by push_cast; exact ⟨by linarith,by linarith [lt_of_not_ge hh]⟩)]
        exact ⟨by linarith, ht.2⟩
    calc
      _ ≤ volume (A∪B) := measure_mono hsub
      _ ≤ volume A + volume B := measure_union_le A B
      _ ≤ ENNReal.ofReal w := by
        unfold A B
        rw [Real.volume_Ico,Real.volume_Ico]
        have hA : 0≤1-u-max 0 (1-u-w) := by
          have := max_le (by linarith : 0≤1-u) (by linarith : 1-u-w≤1-u)
          linarith
        by_cases h : w≤1-u
        · rw [max_eq_right (by linarith : 0≤1-u-w),
            ENNReal.ofReal_eq_zero.2 (by linarith : 1-(2-u-w)≤0),add_zero]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [max_eq_left (by linarith : 1-u-w≤0), ← ENNReal.ofReal_add (by linarith)
            (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · calc
      _ ≤ volume (Ico (0:ℝ) 1) := measure_mono fun _ ht => ht.1
      _ ≤ ENNReal.ofReal w := by
        rw [Real.volume_Ico,sub_zero]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge hw')

#print axioms shifted_floor_cut_measure
end
end LondonUniform
